"""Specialize a six-bit lookup to the resident ballot on one powered board."""
from streaming_8x4_tt_rehearsal import digest
from streaming_transport import Opcode
from streaming_wire_cases import require

from . import bank, two_pins, two_wires
from .bench import simulate


def loads(job):
    """Read words and START counts from the actual commands, including both reloads."""
    steps = [[] for _ in job.phases]
    for image, port in zip(job.images, job.plans, strict=True):
        idle = [image.idle_levels, image.idle_enabled]
        words = list(image.words)
        buffer = []
        i, generation = 0, 1
        for t, req, _ in port.frames:
            data = req.payload
            if req.opcode == Opcode.WRITE:
                require(data >> 122 == len(buffer), "Unexpected write address")
                buffer.append((data >> 58) & ((1 << 64)-1))
            elif req.opcode == Opcode.COMMIT:
                require(data >> 121 == len(buffer) > 0, "Wrong program length")
                words, buffer = buffer, []
                generation += 1
                idle = [data >> 118 & 7, data >> 115 & 7]
            elif req.opcode == Opcode.START:
                require(not buffer and i < len(steps) and t == job.phases[i].launch,
                        "Missing upload or wrong launch")
                require(data >> 112 == generation == job.phases[i].tag >> 16,
                        "START does not target the installed image")
                steps[i].append([*idle, data >> 96 & 65535, *words])
                i += 1
        require(i == len(steps) and not buffer, "Incomplete session")
    return steps


def claim(job, row, control):
    """Check the two separate installed computations, with explicit initialization boundaries."""
    steps = loads(job)
    checks = [f"""import Pinwheel.Collective.SingleBusBridge

open Pinwheel.Collective Pinwheel.Collective.SingleBus
open Pinwheel.Program.StreamingReady (encode)

def ports := List.finRange 7
def input : Address := {job.x}
def flight : Board := ⟨fun i j => if i = 4 ∧ j = 6 then 3 else 0, by decide +kernel⟩
def swap (i : Port) := decide (i = 6)
def tapsAt (order : Port → Bool) := ports.map fun i =>
  let p := Layout.pair Seven.bank order flight i
  [p.x,p.y].map fun line => line.map fun tap => [tap.chip.val,tap.pin.val,tap.delay]

-- The control loses a necessary observation. Its timeout is checked separately in RTL.
example : tapsAt Layout.order = {bank.wires(job)} ∧
    tapsAt swap = {bank.wires(control)} := by decide +kernel

example : ¬Keeps (Layout.front Seven.bank swap) := by
  rw [Layout.fits]
  unfold Layout.Fits
  decide +kernel
"""]
    for j, pitch in enumerate(("plain", "spare")):
        r = row["phases"][j]
        actual = str(bool(r["rx"])).lower()
        checks.append(f"""
example : ports.map (fun i =>
    let c := image Bridge.rule i .{pitch}
    [c.program.idle.levels.toNat,c.program.idle.enabled.toNat,count input i] ++
      c.words.map BitVec.toNat) = {steps[j]} := by decide +kernel

example : boardBit flight input .{pitch} = {r["selected"]} ∧
    sample input flight .{pitch} = {r["sample"]} := by decide +kernel

example : Returns Bridge.rule input flight {actual} .{pitch} Layout.shared := by
  rw [only _ _ _ _ .{pitch} Layout.shared]
  decide +kernel
""")
    checks.append("""
def ballot (mask : Nat) (i : Port) := mask.testBit i.val

def resident (mask : Nat) := ports.map fun i =>
  let c := Seven.Echo.code 4
  [c.idle.levels.toNat,c.idle.enabled.toNat,(Seven.Echo.choice (ballot mask i)).left.toNat] ++
    (List.range c.length).map fun j => (encode ((c.fetch j).getD .fault)).toNat
""")
    for j in range(2, 6):
        phase = job.phases[j].program
        mask = phase.proposals
        result = str(bool(row["phases"][j]["answer"])).lower()
        bad = "none" if phase.fault is None else f"some {phase.fault}"
        if phase.fault is None:
            limit, rewrite, finish = "", "", "cases e.firstFault <;> decide +kernel"
        else:
            limit = f" (h : e.firstFault = {str(bool(phase.act(6))).lower()})"
            rewrite, finish = ", h", "decide +kernel"
        checks.append(f"""
example : resident {mask} = {steps[j]} := by decide +kernel

-- Every allowed initial state and later fault history. Both input orders are covered.
example (e : BallotRun) (p : e.proposal = ballot {mask}) (f : e.fault = {bad}){limit} :
    e.Decides {result} := by
  rw [e.decide_iff, BallotRun.active, p, f{rewrite}]
  unfold Seven.Both Seven.line
  {finish}
""")
    return "\n".join(checks)


def perform(out, tools, x, claims):
    print(f"II → III   Seven powered chips, two wires. Input {x:06b}, ports numbered 0–6.", flush=True)
    shared, lost = (two_wires.install(x, board=b) for b in (two_pins.NORMAL, two_pins.BROKEN))
    results = {}
    for label, run, board in (("shared", shared, two_pins.NORMAL), ("lost", lost, two_pins.BROKEN)):
        traces, = simulate(out, tools, label, [run])
        results[label] = two_pins.inspect(run, traces, board)
    require(digest(out / "shared/replay/stimulus.hex") == digest(out / "lost/replay/stimulus.hex"),
            "Control changed stimulus")
    a, b = (results[k]["phases"] for k in ("shared", "lost"))
    require([r["answer"] for r in a[2:]] == [r["answer"] for r in b[2:]],
            "Swapping input order changed a ballot")
    require(a[0]["answer"] == a[3]["answer"] and a[1]["answer"] == a[2]["answer"],
            "The two computations disagree")
    for r in a[:2]:
        print(f"     Lookup {r['pitch']}   address {r['selected']:2d}   sample {r['sample']}   RX {r['rx']}")
    print("     Resident ballot   records 0–6   1 completed, 0 timeout, - ignored")
    for name, r in zip(("same rule", "one tick", "force low", "release"), a[2:], strict=True):
        bits = "".join("-" if v is None else str(int(v)) for v in r["honest"])
        print(f"     {name:10s} {r['mask']:07b}    {bits}    decision {int(r['answer'])}")
    print("     Control   swap inputs on port 5. Both RX bits read 1, both table statuses report FAULT.")
    print("               The four ballots are unchanged. The two table results are invalid.")
    c = results["shared"]["cost"]
    print(f"     Per session   {c['words']} words, {c['commands']} commands, {c['service']} active port ticks,"
          f" {c['wall']} clocks. Two warm uploads. No intermediate host decision.")
    claims.add("board", claim(shared.job, results["shared"], lost.job))
    return results
