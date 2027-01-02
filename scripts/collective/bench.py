"""Small local RTL fixtures for the Python programs in docs/programmability.

The command-line checks use the same builders, with their own reference
answers. The fixtures deliberately take no expected chip outputs.
"""
from contextlib import contextmanager
from time import time_ns

from streaming_8x4_jane_street_behavior import DEPTH, bridge_source, compile_model
from streaming_peers import StreamingJTAGPeer, StreamingSPIPeer
from streaming_ready_hx711 import Sensor, TwoReadPeer
from streaming_ready_peers import StreamingI2cPeer, payloads as i2c_payloads
from streaming_ready_transport import ReadyHost
from streaming_rtl import QuadRTL
from streaming_transport import QuadTransport
from streaming_uart_peers import AbsoluteUartPeer, UartPlan
from streaming_wire_cases import EdgeTrace, payloads

from . import parallel, sensor_clock
from .wires import instances
from .toolchain import fresh, inputs, save, setup, tool, unchanged


def compile_chip(out, tools):
    compiler, _, files = tools
    bridge = out / "bridge.sv"
    bridge.write_text(bridge_source(DEPTH))
    exe, log = compile_model(compiler, out, "rtl", [*files, bridge])
    save(out / "build.json", log)
    return exe


def simulate(out, tools, name, runs):
    compiler, vvp, files = tools
    machine, log = parallel.compile_network(compiler, vvp, files, out / name, runs[0].job.wires)
    save(out / name / "build.json", log)
    return machine.run(out / name / "replay", runs)


def local():
    out = fresh(f"bench-{time_ns()}")
    print("Local pins in", out)
    return out, (tool("iverilog"), tool("vvp"), inputs(None, None)["rtl"])


def pins(run):
    """Drive all ports on their declared schedules and return their public observations."""
    traces, = simulate(*local(), "network", [run])
    return traces


def observe(job, *, prove=False):
    """Run a Flow fabric or a loaded date program. Check the pins after execution."""
    from . import demo_checks
    from .fabric import Transfer

    if isinstance(job, Transfer):
        from .fabric_pins import claim, inspect
        kind = "fabric"
    else:
        from .demo_dates import claim
        from .flow_date_pins import inspect
        kind = "dates"

    out = fresh(f"bench-{time_ns()}")
    print("Local pins in", out, flush=True)
    _, files, compiler, vvp, info = setup(out)
    traces, = simulate(out, (compiler, vvp, files["rtl"]), "network", [parallel.Run(job)])
    row = inspect(job, traces)
    unchanged(None, None, files, info)
    save(out / "result.json", row)
    checks = demo_checks.Checks()
    checks.add(kind, claim(job, traces, row))
    receipt = checks.write(out, {kind: row})
    if prove:
        receipt = demo_checks.prove(out, receipt)
    save(out / "lean.json", receipt)
    return row


def certify(*scripts):
    """Read back Flow declarations and uploads in Lean, without a simulation."""
    from . import demo_checks, source_check

    out = fresh(f"source-{time_ns()}")
    print("Local proof in", out, flush=True)
    programs = [(script, script.compile()) for script in scripts]
    checks = demo_checks.Checks()
    checks.add("source", source_check.claim(programs))
    receipt = checks.write(out, {"source": [image.words for _, image in programs]})
    result = demo_checks.prove(out, receipt)
    save(out / "lean.json", result)
    return result


@contextmanager
def device(*scripts):
    """Keep one powered chip, queue and host through all the loads.

    Optionally give the expected scripts in upload order. On normal exit
    check one successful START per image on the ordinary quad schedule.
    Keep the raw trace even if replay fails. Omit scripts for other sessions.
    """
    out, tools = local()
    exe = compile_chip(out, tools)
    trace = EdgeTrace(out / "pins.bin")
    try:
        with QuadRTL(tools[1], exe, record_limit=0, record_sink=trace) as chip:
            host = ReadyHost(QuadTransport(chip), depth=DEPTH)
            host.initialize()
            yield host, chip
    finally:
        record = trace.close()
        save(out / "trace.json", record)
    if scripts:
        from .script_pins import check_recording
        check_recording(out / "pins.bin", scripts)
    print(record["edges"], "edges", record["sha256"])


def pair(vvp, exe, out, name, trial):
    def runner(label, n, *, scripted):
        return instances(vvp, exe, out / label, n, scripted=scripted)
    return sensor_clock.run(runner, name, trial)


def watch(trial):
    """Run the original sensor program and a second chip connected only to its clock."""
    out, tools = local()
    row = pair(tools[1], compile_chip(out, tools), out, "clock", trial)
    save(out / "result.json", row)
    return row


def send_byte(host, chip, value, quarter=4):
    start = chip.cycle + 16
    chip.device = AbsoluteUartPeer(UartPlan(quarter, value, start, "valid"))
    host.transport.idle(16 + 40 * quarter + 8)


def i2c_target(plan):
    return StreamingI2cPeer(plan, i2c_payloads()[1], profile="varying")


def connect(chip, protocol, count):
    tx, rx, bits, _ = payloads(protocol, count)
    chip.device = (StreamingSPIPeer(tx, rx) if protocol == "spi" else
                   StreamingJTAGPeer(int.from_bytes(tx, "little"), int.from_bytes(rx, "little"), count))
    return bits


def sensor(chip):
    chip.device = TwoReadPeer(Sensor(-123456, chip.cycle + 600))
