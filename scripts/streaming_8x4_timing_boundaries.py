"""Digital pin timing boundary cases for a pinned Pinwheel release.

Run against the exact zero-delay Icarus model from the release behavior
replay. These tests vary samples on whole core clock edges.
"""

import argparse
from dataclasses import replace
from fractions import Fraction
from functools import partial
import json
from math import ceil
from pathlib import Path

from pad_io import PadDrive
from streaming_8x4_bringup import DEPTH, TOP
from streaming_8x4_e982_native import require, sha, write
from streaming_8x4_jane_street_behavior import PDK_MODELS, artifact, compile_model
from submission_precheck import FROZEN, add_design, view_hashes
from streaming_compile import jtag_image
from streaming_peers import StreamingJTAGPeer, StreamingSPIPeer
from streaming_ready_compile import Instruction, i2c_image, lower, spi_image
from streaming_ready_peers import StreamingI2cPeer, expected_rx
from streaming_ready_transport import ReadyHost, pack_read
from streaming_ready_wrapper import bridge_source
from streaming_rtl import QuadRTL
from streaming_transport import Code, Opcode, QuadTransport, StreamTransportError
from streaming_uart_compile import uart_image
from streaming_wire_cases import payloads


class Override:
    def __init__(self, peer, at_edge):
        self.peer = peer
        self.at_edge = at_edge

    def drive(self, cycle, pads, ui=0):
        drive = self.peer.drive(cycle, pads, ui)
        if cycle + 1 not in self.at_edge:
            return drive
        level = self.at_edge[cycle + 1]
        assert drive.enabled & 1
        return replace(drive, levels=(drive.levels & ~1) | level)


def serial_run(open_rtl, protocol, mode, half, tco=0, overrides=None):
    size = 16
    tx, rx, tx_bits, expected = payloads(protocol, size)
    if protocol == 'spi':
        peer = StreamingSPIPeer(tx, rx, half_cycles=half, mode=mode, tco=0)
        image = spi_image(half, mode=mode)
    else:
        peer = StreamingJTAGPeer(int.from_bytes(tx, 'little'), int.from_bytes(rx, 'little'),
                                 size, half_cycles=half, tco=0)
        legacy = jtag_image(half)
        image = lower((Instruction(row.operation, row.cell) for row in legacy.source.instructions),
                      idle_levels=legacy.idle_levels, idle_enabled=legacy.idle_enabled)
    # Alter only the model peer's reply delay so boundary misses can be tested.
    peer.tco = tco
    observations = []
    with open_rtl(record_sink=observations.append) as rtl:
        host = ReadyHost(QuadTransport(rtl), depth=2)
        host.initialize()
        loaded = host.load(image)
        rtl.device = Override(peer, overrides) if overrides else peer
        pending = loaded.submit(tx_bits, bit_count=size)
        terminal = pending.wait(max_exchanges=24)
        assert not terminal.fault and len(pending.rx_bits) == size
        pending.release()
        rtl.device = None
    leading = [edge for edge, high in peer.clock_edges if high]
    if protocol == 'jtag':
        leading = leading[9:9 + size]
    assert len(leading) == size
    assert peer.bits == list(peer.expected if protocol == 'spi' else tx_bits)
    first_launch = (peer.selected_at if protocol == 'spi' else
                    max(edge for edge, high in peer.clock_edges if not high and edge < leading[0]))
    return leading, tuple(pending.rx_bits), tuple(expected), observations, peer.clock_edges, first_launch


def serial_checks(open_rtl):
    results = []
    for protocol, mode in [('spi', 0), ('spi', 2), ('jtag', None)]:
        for half in (3, 4):
            leading, baseline, expected, base_obs, clock_edges, first_launch = serial_run(
                open_rtl, protocol, mode, half)
            assert baseline == expected
            index = 2
            edge = leading[index]
            variants = []
            for value in (0, 1):
                overrides = {edge - 3: 1 - value, edge - 2: value}
                edges, actual, _, observations, _, _ = serial_run(
                    open_rtl, protocol, mode, half, overrides=overrides)
                assert edges == leading
                assert actual[:index] == baseline[:index] and actual[index + 1:] == baseline[index + 1:]
                for reference, changed in zip(base_obs, observations, strict=True):
                    assert reference['pins'] == changed['pins']
                    if changed['cycle'] not in (edge - 3, edge - 2):
                        assert reference['drive'] == changed['drive']
                    else:
                        assert changed['observation']['edge_inputs'] & 1 == overrides[changed['cycle']]
                variants.append(int(actual[index]))
            assert variants == [0, 1]
            delays = {}
            for tco in range(half - 2, half + 1):
                _, actual, _, _, _, _ = serial_run(open_rtl, protocol, mode, half, tco=tco)
                delays[str(tco)] = sum(a != b for a, b in zip(actual, expected, strict=True))
            assert delays[str(half - 2)] == 0 and delays[str(half - 1)] > 0
            prior = max(n for n, high in clock_edges if not high and n < edge)
            results.append(dict(protocol=protocol, mode=mode, half=half, capture=edge,
                                preceding_trailing=prior, first_launch_to_data=leading[0] - first_launch,
                                e_minus_2_zero_then_one=variants,
                                reply_mismatches_by_callback_tco=delays))
    return results


def host_checks(open_rtl):
    stable = []
    for phase in (1, 2):
        with open_rtl() as rtl:
            transport = QuadTransport(rtl, phase_cycles=phase)
            host = ReadyHost(transport, depth=2)
            host.initialize()
            loaded = host.load(uart_image(4))
            stable.append(dict(phase=phase, generation=loaded.generation, cycles=rtl.cycle))
    results = []
    for phase in (1, 2):
        for bump in (-1, 0, 1):
            with open_rtl() as rtl:
                transport = QuadTransport(rtl, phase_cycles=phase)
                host = ReadyHost(transport, depth=2)
                host.initialize()
                tick = rtl.tick
                # The first actual request after initialization is WRITE. Flip
                # MOSI lane 1 on one raw core edge of its third nibble.
                start = rtl.cycle
                edge = start + 2 + 5 * phase
                changed = []
                def perturb(**pins):
                    if rtl.cycle + 1 == edge + bump:
                        changed.append((rtl.cycle + 1, pins['sck'], pins['mosi']))
                        pins['mosi'] ^= 2
                    return tick(**pins)
                rtl.tick = perturb
                try:
                    receipt = transport.request(Opcode.WRITE, address=0, word=uart_image(4).words[0])
                    assert bump != 0 and receipt.code is Code.ACCEPTED
                    result = receipt.code.name
                except StreamTransportError as error:
                    assert bump == 0 and 'framing rejection' in str(error), error
                    assert transport.inflight is not None
                    rtl.tick = tick
                    assert transport.recover().code is Code.ACCEPTED
                    result = 'framing rejection followed by successful exact retry'
                assert len(changed) == 1
                results.append(dict(phase=phase, offset=bump, sample=changed, result=result))
    return dict(stable=stable, perturbations=results)


def uart_run(open_rtl, q, bit_period, phase, late):
    received = []
    payload = 0x55
    with open_rtl(record_sink=received.append) as rtl:
        transport = QuadTransport(rtl)
        host = ReadyHost(transport, depth=2)
        host.initialize()
        loaded = host.load(uart_image(q))
        pending = loaded.submit(bit_count=8)
        start_transition = rtl.cycle + 16 + phase
        first = ceil(start_transition) + late
        symbols = [0, *(int(bool(payload & (1 << bit))) for bit in range(8)), 1]

        class Line:
            def drive(self, cycle, pads, ui=0):
                edge = cycle + 1
                index = (edge - start_transition) // bit_period
                high = 1 if edge < first or not 0 <= index < 10 else symbols[index]
                return PadDrive(high, 1)

        rtl.device = Line()
        before = len(received)
        transport.idle(40 * q + 30)
        outcome = pending.wait(max_exchanges=12)
        terminal = next(r['cycle'] for r in received[before:] if not r['observation']['busy'])
        bits = tuple(pending.rx_bits)
        pending.release()
        rtl.device = None
        return dict(payload=sum(int(bit) << i for i, bit in enumerate(bits)), count=len(bits),
                    fault=outcome.fault, completion_relative_to_first_low=terminal - first)


def uart_checks(open_rtl):
    results = []
    for hz, baud, q in [(4_000_000, 115200, 9), (4_000_000, 9600, 104), (50_000_000, 115200, 109)]:
        nominal = Fraction(hz, baud)
        for phase, late in [(Fraction(0), 0), (Fraction(1, 16), 1), (Fraction(15, 16), 1)]:
            result = uart_run(open_rtl, q, nominal, phase, late)
            assert result == dict(payload=0x55, count=8, fault=False,
                                  completion_relative_to_first_low=38 * q + 3), result
            results.append(dict(hz=hz, baud=baud, q=q, phase=str(phase), late=late, **result))
        # With alternating data and an idle-high stop, a late final data
        # sample makes the last bit read HIGH rather than its declared LOW.
        end_of_last_data = Fraction(2 + 34 * q, 9)
        for adjustment in (Fraction(1, 16), Fraction(-1, 16)):
            period = end_of_last_data + adjustment
            result = uart_run(open_rtl, q, period, Fraction(1, 16), 1)
            results.append(dict(hz=hz, q=q, boundary_period=str(period), **result))
            assert result['payload'] == (0x55 if adjustment > 0 else 0xD5), result
            assert result['count'] == 8 and not result['fault'], result
    return results


def i2c_checks(open_rtl, profiles=((4, 4, 31), (5, 3, 255), (18, 18, 255), (256, 240, 255))):
    results = []
    data = bytes(range(64))
    plan = pack_read(0x52, len(data))
    for low, high, budget in profiles:
        for shift in (-1, 0, 1):
            with open_rtl() as rtl:
                transport = QuadTransport(rtl)
                host = ReadyHost(transport, depth=2)
                host.initialize()
                image = i2c_image(low, high, budget, stretch_bound=budget - 3)
                loaded = host.load(image)
                # 'late' remains the peer profile for the deliberate timeout.
                # For one poll early only, move the peer's release callback.
                peer = StreamingI2cPeer(plan, data, profile='late' if shift == 1 else 'lastpoll',
                                        low_cycles=low, high_cycles=high, wait_budget=budget)
                if shift == -1:
                    peer.wait_budget -= 1
                rtl.device = peer
                pending = loaded.submit(plan.tx_bits, bit_count=plan.bit_count)
                transport.idle(64)
                pending.pump(max_bits=32)
                check_prefix = low == 256 and shift != 1
                if check_prefix:
                    # Observe progress past the stretched data slot at the
                    # slow programmed SCL period, then cancel this trial.
                    for _ in range(100):
                        if len(peer.bits) >= 13 or pending.last.retained:
                            break
                        pending.pump()
                    assert len(peer.bits) >= 13 and pending.last.busy and not pending.last.fault
                    assert tuple(map(bool, peer.bits)) == expected_rx(plan, data)[:len(peer.bits)]
                    fault, count = pending.last.fault, len(peer.bits)
                    rtl.device = None
                    assert host.warm_reset().code is Code.ACCEPTED
                else:
                    result = pending.wait(max_exchanges=240)
                    fault, count = result.fault, len(pending.rx_bits)
                    assert fault == (shift == 1)
                    assert pending.rx_bits == expected_rx(plan, data)[:count]
                    assert count == (11 if shift == 1 else 585), count
                alignment = peer.deadline_alignment
                first_raw_offset = alignment['first_raw_high'] - alignment['master_release'] - 1
                assert first_raw_offset == budget - 3 + shift
                results.append(dict(low=low, high=high, budget=budget,
                                    first_raw_offset=first_raw_offset, fault=fault, bits=count,
                                    observation='public bus prefix' if check_prefix else 'host readback'))
    return results


def build_model(release, models, compiler, out, design):
    netlist = release / 'release' / (TOP + '.v')
    vendor = {models / name: digest for name, digest in PDK_MODELS.items()}
    expected = {release / 'release' / name: value for name, value in view_hashes(design).items()}
    expected.update(vendor)
    for path, digest in expected.items():
        require(sha(path) == digest, f'Selected release or vendor model hash differs for {path}')

    out.mkdir(parents=True, exist_ok=False)
    bridge = out / 'bridge.sv'
    bridge.write_text(bridge_source(DEPTH))
    executable, compile_receipt = compile_model(compiler, out, 'exact', [*vendor, netlist, bridge])
    for path, digest in expected.items():
        require(sha(path) == digest, f'Input changed during model compilation: {path}')
    write(out / 'model.json', dict(inputs={str(path): digest for path, digest in expected.items()},
                                 compiler=artifact(compiler), bridge=artifact(bridge), compile=compile_receipt))
    return executable


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('vvp', type=Path, help='VVP executable or wrapper for a relocated CAD installation')
    parser.add_argument('model', nargs='?', type=Path, help='exact.vvp from the archived release evidence')
    suites = {'serial': serial_checks, 'host': host_checks, 'uart': uart_checks, 'i2c': i2c_checks}
    parser.add_argument('suite', choices=suites)
    parser.add_argument('--release', type=Path, help='path to the unpacked release overlay')
    parser.add_argument('--models', type=Path, help='directory containing the pinned vendor Verilog')
    parser.add_argument('--iverilog', type=Path, help='Icarus compiler for the fresh model')
    parser.add_argument('--out', type=Path, help='new directory for the compiled model and its receipt')
    add_design(parser)
    args = parser.parse_args()
    if not __debug__:
        parser.error('this diagnostic requires assertions')
    build_options = (args.release, args.models, args.iverilog, args.out)
    if args.model is not None:
        if any(build_options) or args.design != FROZEN:
            parser.error('choose the archived model or supply all four fresh-build options')
        expected = 'c7b1917969a60f9107ff889ad3255fdd45ee05bcfb22348b3848a351e7c2d81a'
        if sha(args.model) != expected:
            parser.error('expected the archived exact.vvp for the frozen 8×4')
        model = args.model.resolve(strict=True)
    else:
        if not all(build_options):
            parser.error('provide the archived model or --release, --models, --iverilog and --out')
        model = build_model(args.release.resolve(strict=True), args.models.resolve(strict=True),
                            args.iverilog.resolve(strict=True), args.out.resolve(), args.design)
    open_rtl = partial(QuadRTL, args.vvp.resolve(strict=True), model, record_limit=0)
    print(json.dumps(suites[args.suite](open_rtl), indent=2))


if __name__ == '__main__':
    main()
