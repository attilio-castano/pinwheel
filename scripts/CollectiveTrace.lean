import Pinwheel.Collective.Check
import Pinwheel.Collective.Five

/-! Source-level reference for cold comparison and SNI witnesses.
Emit the same 20-byte public record layout as streaming_wire_cases.EdgeTrace.
Order is mode, device, ascending edge. Nothing here reads the simulator. -/
open Pinwheel.Program.StreamingReady
open Pinwheel.Collective.Comparison.Board

private def row (dst : ByteArray) (i : Session.Pins) (miso : BitVec 4) (ready : Bool)
    (core : State 1) : ByteArray := Id.run do
  let edge := dst.size / 20 + 1
  let levels := core.pins.levels.toNat
  let enabled := core.pins.enabled.toNat
  let raw := i.rawInputs.toNat
  let wires := raw ||| (252 ^^^ (enabled <<< 2)) ||| ((levels &&& enabled) <<< 2)
  let fields := [edge, edge >>> 8, edge >>> 16, edge >>> 24,
    i.initialize.toNat, i.csn.toNat, i.sck.toNat, i.mosi.toNat, raw, 3, 0, 255,
    miso.toNat, ready.toNat, core.phase.busy.toNat, levels, enabled, wires, 255, raw]
  return fields.foldl (fun bytes v => bytes.push v.toUInt8) dst

private def loadTrace (inputs : List Session.Pins) : ByteArray := Id.run do
  let mut bytes := row ByteArray.empty BootPins.coldPin 0 false {}
  let mut loader := ({} : Loader.State)
  for pin in inputs do
    let data := loader.host.miso (pin.host (Loader.status loader pin))
    loader := Loader.step loader pin
    bytes := row bytes pin data loader.host.ready (Loader.core loader)
  return bytes

private def emitCase (lt eq : Bool) (x y : BitVec 8) : IO Unit := do
  let mut bytes := four fun p => loadTrace (upload (device lt eq p))
  let mut states := initial lt eq
  for sample in before x y ++ afterGO x y do
    let pins := supplied states sample
    let next := advance lt eq states sample
    bytes := four fun p =>
      let pin := pins.get p
      let pre := states.get p
      let post := next.get p
      let data := pre.host.miso (pre.hostInput false pin)
      row (bytes.get p) pin data post.host.ready post.core
    states := next
  let out ← IO.getStdout
  for p in [Port.left, .right, .flag, .gate] do
    out.write (bytes.get p)

open Pinwheel.Collective

private def emitFive (width : Nat) : IO Unit := do
  let inputs := Playback.upload Five.image
  let mut bytes := loadTrace inputs
  let mut pre := Loader.seed inputs
  for pin in Five.script width do
    let post := pre.step Five.image.program false pin
    let data := pre.host.miso (pre.hostInput false pin)
    bytes := row bytes pin data post.host.ready post.core
    pre := post
  (← IO.getStdout).write bytes

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["cold"] =>
    emitCase true false 128 127
    emitCase false true 165 165
    emitCase true true 127 128
  | ["sni"] =>
    emitFive 1
    emitFive 2
  | _ => throw (IO.userError "Expected cold or sni")
