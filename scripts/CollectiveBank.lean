import Pinwheel.Collective.Bank
import Lean.Data.Json
import Std.Data.HashMap

/-! A network with integral clock dividers, before any RTL or gate replay.
Input contains words, wiring and host drives only. Emit cold uploads
in port order, then interleave the running ports that take an edge at each clock.
Rows have the same 20-byte format as the public pin runner. -/
open Pinwheel.Program.StreamingReady Pinwheel.Collective.Bank

private structure Lead where
  chip : Nat
  pin : Nat
  delay : Nat
  deriving Lean.FromJson, BEq, Hashable

private structure Spec where
  words : List Nat
  idle : Nat
  x : List Lead
  y : List Lead
  host : String
  joined? : Option Bool
  period? : Option Nat
  deriving Lean.FromJson

private def Spec.joined (s : Spec) := s.joined?.getD false

private structure UnitSpec where
  program : Program
  upload : List Session.Pins
  wires : Pair Nat
  host : ByteArray
  period : Nat

private def link (n : Nat) (d : Lead) : Except String (Tap Nat) := do
  if d.chip ≥ n then throw "No such driver"
  if h : d.pin < 3 then return ⟨d.chip, ⟨d.pin, h⟩, d.delay⟩
  throw "No such output pin"

private def unpack (n : Nat) : Except String Instruction := do
  if n ≥ 2^64 then throw "Out of range word"
  let w := BitVec.ofNat 64 n
  let field := fun (i b : Nat) => BitVec.extractLsb' i b w
  let budget : Fin 256 := (field 54 8).toFin
  let limit : WaitLimit := if h : budget = 0 then .unbounded else .misses (budget.pred h)
  let g : Guard := {mask := field 50 2, expected := field 52 2, limit}
  -- Recompile and compare every bit, including the encoded guard budget.
  let c : Cell :=
    { lowDuration := (field 3 8).toFin
      highDuration := (field 11 8).toFin
      lowPins := ⟨field 19 3, field 22 3⟩
      highPins := ⟨field 25 3, field 28 3⟩
      txOutput := Fin.ofNat 3 (field 31 2).toNat
      rxInput := (field 33 1).toFin
      transmit := w.getLsbD 34
      receive := w.getLsbD 35
      lastLowLevels := field 36 3
      lastHighLevels := field 39 3
      txInvert := w.getLsbD 42
      txEnableMode := w.getLsbD 43
      lastLowEnabled := field 44 3
      lastHighEnabled := field 47 3 }
  match (field 0 3).toNat with
  | 0 => return .pulse c
  | 1 => return .stream c (if w.getLsbD 62 then some g else none)
  | 2 => return .halt
  | 3 => return .fault
  | 4 => return .driveWait c.lowPins g
  | _ => throw "Unknown opcode"

private def prepare (n width : Nat) (s : Spec) : Except String UnitSpec := do
  if s.idle ≥ 8 then throw "Invalid idle mask"
  let period := s.period?.getD 1
  unless period > 0 do throw "Clock divider must be positive"
  let source ← s.words.mapM unpack
  let idle : Pins := {enabled := BitVec.ofNat 3 s.idle}
  let image ← compile source idle
  unless image.words.map BitVec.toNat == s.words do throw "Different encoded words"
  -- Deselected clocks go after reset and before WRITE 0. Check the
  -- whole padded stream, keeping sequence numbers and COMMIT aligned.
  let gap := 245 * (width - s.words.length)
  let upload := List.replicate gap (Pinwheel.Program.Streaming.BootPins.idlePin 3) ++
    BootPins.compiled image (if s.joined then 3 else 0)
  unless Pinwheel.Program.Streaming.BootPins.check image.words idle
      BootPins.initialControl 0 false upload do throw "Upload check failed"
  let bytes := s.host.toUTF8
  for ch in bytes.data do
    unless ch ≥ 48 && ch < 112 do throw "Expected one host symbol per clock"
  return ⟨image.program, upload, ⟨← s.x.mapM (link n), ← s.y.mapM (link n)⟩, bytes, period⟩

private def record (bytes : ByteArray) (edge : Nat) (i : Session.Pins)
    (miso : BitVec 4) (ready : Bool) (core : State 1) : ByteArray := Id.run do
  let levels := core.pins.levels.toNat
  let enabled := core.pins.enabled.toNat
  let raw := i.rawInputs.toNat
  let wires := raw ||| (252 ^^^ (enabled <<< 2)) ||| ((levels &&& enabled) <<< 2)
  let fields := [edge, edge >>> 8, edge >>> 16, edge >>> 24,
    i.initialize.toNat, i.csn.toNat, i.sck.toNat, i.mosi.toNat, raw, 3, 0, 255,
    miso.toNat, ready.toNat, core.phase.busy.toNat, levels, enabled, wires, 255, raw]
  return fields.foldl (fun dst v => dst.push v.toUInt8) bytes

private def boot (joined : Bool) (inputs : List Session.Pins) : ByteArray × Session.State 1 := Id.run do
  let cold := {BootPins.coldPin with rawInputs := if joined then 3 else 0}
  let mut bytes := record ByteArray.empty 1 cold 0 false {}
  let mut state := ({} : Loader.State)
  for pin in inputs do
    let miso := state.host.miso (pin.host (Loader.status state pin))
    state := Loader.step state pin
    bytes := record bytes (bytes.size/20+1) pin miso state.host.ready (Loader.core state)
  return (bytes, ⟨state.host, Loader.core state⟩)

private def input (x : UInt8) (raw : BitVec 2) : Session.Pins :=
  let code := x.toNat - 48
  {csn := code.testBit 5, sck := code.testBit 4, mosi := BitVec.ofNat 4 code, rawInputs := raw}

-- Resolve a broadcast once, even when each receiver has a private second line.
-- The key includes every delay. Retain the checked tap list from prepare.
private structure Lines where
  index : Std.HashMap (List Lead) Nat := {}
  taps : Array (Line Nat) := #[]

private def Lines.add (ls : Lines) (key : List Lead) (line : Line Nat) : Nat × Lines :=
  match ls.index[key]? with
  | some i => (i, ls)
  | none =>
    let i := ls.taps.size
    (i, ⟨ls.index.insert key i, ls.taps.push line⟩)

private def run (specs : List Spec) : IO Unit := do
  let n := specs.length
  let some first := specs.head? | throw (IO.userError "No devices")
  if specs.any (fun s => s.joined != first.joined) then
    throw (IO.userError "Inconsistent boot mode")
  let width := if first.joined then specs.foldl (fun d s => max d s.words.length) 0 else 0
  let ticks := first.host.toUTF8.size * first.period?.getD 1
  let devs ← IO.ofExcept (specs.mapM (prepare n width))
  let mut lines : Lines := {}
  let mut inputs := #[]
  let out ← IO.getStdout
  let mut states : Array (Session.State 1) := #[]
  let mut offsets := #[]
  let mut window := 0
  for dev in devs, spec in specs do
    unless dev.host.size * dev.period == ticks do throw (IO.userError "Unequal host lengths")
    let (x, ls) := lines.add spec.x dev.wires.x
    let (y, ls) := ls.add spec.y dev.wires.y
    lines := ls
    inputs := inputs.push (x, y)
    for tap in dev.wires.x ++ dev.wires.y do
      window := max window tap.delay
    let (bytes, s) := boot first.joined dev.upload
    states := states.push s
    offsets := offsets.push (bytes.size/20+1)
    out.write bytes
  let mut bytes := ByteArray.empty
  let mut past : List (Array Pins) := []
  for t in [:ticks] do
    let shots := states.map (fun s => s.core.pins) :: past
    let get := fun d j => ((shots.getD d #[]).getD j {})
    let mut after := #[]
    let levels := lines.taps.map (fun line => (high get line).toNat)
    for dev in devs, s in states, start in offsets, pair in inputs do
      if (t+1) % dev.period != 0 then
        after := after.push s
        continue
      let localTick := t / dev.period
      let raw := BitVec.ofNat 2 (levels[pair.1]! + 2*levels[pair.2]!)
      let pin := input dev.host[localTick]! raw
      let cmd := (s.command pin).runtime
      if cmd.initialize || cmd.command == 15 || cmd.command == 1 || cmd.command == 2 then
        throw (IO.userError "New install or reset at runtime")
      let miso := s.host.miso (s.hostInput false pin)
      let post := advance dev.program s pin raw
      let pad := post.core.pins
      if pad.levels &&& pad.enabled != 0 then throw (IO.userError "Strong high driver")
      bytes := record bytes (start+localTick) pin miso post.host.ready post.core
      after := after.push post
    states := after
    past := shots.take window
    if bytes.size ≥ 65536 then
      out.write bytes
      bytes := ByteArray.empty
  out.write bytes
  out.flush

def main : IO Unit := do
  let src ← (← IO.getStdin).readToEnd
  match Lean.Json.parse src >>= Lean.fromJson? (α := List Spec) with
  | .error reason => throw (IO.userError reason)
  | .ok specs => run specs
