"""Compare the unpowered logical netlist used in the proof to the full LVS schematic."""
import re
import tarfile

import streaming_tt_cdl_context as cdl
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
import submission_equivalence as equivalence
from submission_layout import CDL, SCHEMATICS
from submission_package import BUNDLE_ARCHIVE_SHA
from submission_precheck import FROZEN, GUARD, TOP, view_hashes

RAILS = {"VDD": "VPWR", "VSS": "VGND"}


def restore(bundle, destination):
    """Keep the private schematic out of the release ZIP."""
    require(digest(bundle) == BUNDLE_ARCHIVE_SHA, "Wrong reference bundle")
    member = f"bundle/package/cdl/{TOP}.cdl"
    with tarfile.open(bundle, "r|gz") as archive:
        for item in archive:
            if item.name == member:
                require(item.isfile() and item.size == 7273351, "Unexpected complete schematic")
                with destination.open("xb") as output:
                    output.write(archive.extractfile(item).read())
    file_record(destination.parent, destination.name, CDL)


def bit_names(records, vectors):
    """A Yosys width-one signal can be either a scalar or a declared [0:0] bus."""
    out = {}
    for name, data in records.items():
        bits = data["bits"]
        require(bits and not data.get("upto") and not data.get("offset")
                and not data.get("hide_name"), "Unsupported gate name or bit order")
        for i, bit in enumerate(bits):
            label = f"{name}[{i}]" if len(bits) > 1 or name in vectors else name
            require(type(bit) is int and label not in out, "Ambiguous gate net or constant")
            out[label] = bit
    return out


def compare(module, definitions, vectors):
    top = definitions[TOP.upper()]
    cells = module["cells"]
    ports = bit_names(module["ports"], set())
    names = bit_names(module["netnames"], vectors)
    require(top["name"] == TOP and set(top["pins"]) == ports.keys() | set(RAILS.values())
            and all(names.get(p) == b for p, b in ports.items()), "CDL and Verilog boundary mismatch")
    seen, floating, nets, terminals = set(), set(), {}, 0
    for call in top["body"]:
        master, nodes = cdl.child_call(call)
        name = call[0][1:]
        require(name in cells and name not in seen and not any("=" in t for t in call), "Unexpected CDL instance")
        seen.add(name)
        gate = cells[name]
        require(master == gate["type"], f"Cell mismatch on {name}")
        pins = definitions[master.upper()]["pins"]
        require(len(nodes) == len(pins) and RAILS.keys() <= set(pins), f"Wrong terminals on {name}")
        remaining = dict(gate["connections"])
        for pin, net in zip(pins, nodes, strict=True):
            terminals += 1
            if pin in RAILS:
                require(net == RAILS[pin], f"Wrong supply on {name}/{pin}")
            elif pin not in remaining:
                require(re.fullmatch(r"_unconnected_[0-9]+", net) and net not in floating
                        and net not in names and (master, pin) in {
                            ("sg13cmos5l_buf_8", "X"), ("sg13cmos5l_inv_1", "Y"),
                            ("sg13cmos5l_inv_2", "Y"), ("sg13cmos5l_inv_4", "Y"),
                            ("sg13cmos5l_inv_8", "Y")}, f"Unexpected open pin {name}/{pin}")
                floating.add(net)
            else:
                actual = remaining.pop(pin)
                require(net in names and actual == [names[net]], f"Wrong signal on {name}/{pin}")
                require(nets.setdefault(actual[0], net) == net, "CDL splits a Verilog signal")
        require(not remaining, f"Unexpected Verilog pin on {name}")
    require(seen == cells.keys(), "Missing CDL instance")
    return dict(instances=len(cells), terminals=terminals, rails=2 * len(cells), isolated=len(floating),
                signals=terminals - len(floating) - 2 * len(cells), connected_nets=len(nets),
                unused_ports=sorted(ports.keys() - set(nets.values())))


def bind(proof, verilog, schematic, design=FROZEN):
    evidence = equivalence.verify(proof, design)
    file_record(verilog.parent, verilog.name, view_hashes(design)[TOP + ".v"])
    file_record(schematic.parent, schematic.name, SCHEMATICS[design])
    graph = proof / "netlist.json"
    module = read_json(graph)["modules"][TOP]
    definitions = cdl.modules(schematic.read_text())
    vectors = set(re.findall(r"^ *wire \[0:0\] \\(\S+) *;$", verilog.read_text(), re.M))
    require(len(vectors) == 15 and vectors <= module["netnames"].keys(), "Width-one declarations changed")
    result = compare(module, definitions, vectors)
    counts = {FROZEN: (321984, 124098, 41983), GUARD: (333361, 131577, 43911)}
    terminals, signals, nets = counts[design]
    instances = equivalence.INSTANCES[design]
    require(result == dict(instances=instances, terminals=terminals, rails=2 * instances, isolated=78,
                           signals=signals, connected_nets=nets, unused_ports=[f"uio_in[{i}]" for i in range(8)]),
            "Incomplete comparison with the exact logical netlist")
    return dict(**result, proof_sha256=evidence["report_sha256"], graph_sha256=digest(graph),
                netlist_sha256=digest(verilog), cdl_sha256=digest(schematic))
