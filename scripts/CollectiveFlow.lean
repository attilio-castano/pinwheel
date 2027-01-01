import Pinwheel.Collective.FlowPacket
import Pinwheel.Collective.FlowLabels
import Pinwheel.Collective.FlowSchedule
import Pinwheel.Collective.FlowCoreTable
import Pinwheel.Collective.FlowProgramTable
import Pinwheel.Collective.FlowDuoBook
import Lean.Data.Json

/-! Compare offline compilers without sending a purported result or tape to Lean.
One request per line, with little-endian natural numbers for registers.
The output gives every TX bit of the logical split tapes before transport. -/
open Pinwheel.Collective Pinwheel.Collective.Flow
open Duplex Colors Screen

private structure Spec where
  family : String
  n : Nat
  k : Nat
  x : Nat
  bit : Nat
  values : Array Nat
  deriving Lean.FromJson

private structure Out where
  active : Nat
  locals : List String
  strobe : String
  marker : String
  measure : String
  table : String
  deriving Lean.ToJson

private def send (bs : List Bool) :=
  String.ofList (bs.map (fun b => if b then '1' else '0'))

private def output {ι : Type} (g : List ι) (w : List (Action ι))
    (back : Nat) (late : Bool := true) (low : Bool := false) : Out :=
  let n := w.length
  let mask := fun k => if k = n-back then (⟨!late,late⟩ : Pair) else empty
  { active := n
    locals := g.map fun i => send (Packet.site i w)
    strobe := send (Packet.enable n)
    marker := send (Packet.renewal w)
    measure := send (Packet.meter n mask)
    table := send (Packet.policy n low) }

private def number {ι : Type} (g : List ι) (idx : ι → Nat) (x : ι → Bool) :=
  g.foldl (fun a i => if x i then a + 2^idx i else a) 0

private def sliced (k l : Nat) (s : Spec) : Except String Out := do
  let idx : Fin k ⊕ Fin l → Nat := Sum.elim Fin.val (fun j => k+j.val)
  let g := Flow.indices (List.finRange k) (List.finRange l)
  let z (i) := s.x.testBit (idx i)
  let f (x : Bits (Fin k) (Fin l)) :=
    let y := s.values[number g idx x]!
    fun i => y.testBit (idx i)
  let some j := g[s.bit]? | throw "Invalid bit"
  return output (Flow.sites k l) (ask (compiled k l z [f]) (chooseBit j)) 1 false

/-- Interchange the two proven equivalent implementations at one point. -/
private structure Plans (n : Nat) where
  edits : (SetOf n → SetOf n) → List (InPlace.Edit (SetOf n))
  steps : (SetOf n → SetOf n) → List (Hub.Step (SetOf n))

local instance instEq {n : Nat} : DecidableEq (SetOf n) := InPlace.equal

private def planner (n : Nat) (functional : Bool) : Plans n :=
  if functional then ⟨InPlace.edits,Hub.plan nobody (rows n)⟩
  else ⟨Labels.edits,Labels.steps⟩

private theorem same (n : Nat) : planner n true = planner n false := by
  simp only [planner,↓reduceIte,Bool.false_eq_true]
  rw [show @Labels.edits n = InPlace.edits from funext (fun _ => Labels.edits_eq)]
  rw [show @Labels.steps n = Hub.plan nobody (rows n) from funext (fun _ => Labels.steps_eq)]

private def compileSpec (functional : Bool) (s : Spec) : Except String Out := do
  let n := s.n
  if n > 8 || s.k > n || s.x >= 2^n || s.values.size != 2^n ||
      s.values.any (· >= 2^n) then throw "Invalid table dimensions or value"
  if s.family == "slice" then return ← sliced s.k (n-s.k) s
  if h : s.bit < n then
    let i : Fin n := ⟨s.bit,h⟩
    let g := List.finRange n
    let reg (m : Nat) : SetOf n := fun j => m.testBit j.val
    let x := reg s.x
    let f (z : SetOf n) := reg s.values[number g Fin.val z]!
    let m := solo i
    let pl := planner n functional
    match s.family with
    | "inplace" =>
      let w := Logic.scratch.compile true x ((pl.edits f).flatMap InPlace.emit)
      return output (InPlace.layout n) (ask w (Logic.query Logic.scratch i)) 1 false
    | "core" =>
      let ops := (pl.edits f).flatMap (Core.code g)
      return output g (ask (seed x :: ops.map Core.Op.emit) m) 1 false
    | "four" =>
      let ops := (pl.edits f).flatMap (Four.code g)
      return output g (Four.tape (Four.load x ++ ops ++ Four.check m)) 2
    | "trio" =>
      let w := [.A (opposite x)] ++ (pl.steps f).flatMap (Trio.book _).block ++ Listen.solo.map (Trio.rename m)
      return output g (Trio.tape w) 3
    | "duo" | "double" =>
      let b := s.family == "double"
      let check := if b then Listen.ballot else Listen.short
      let w := [.A (opposite x)] ++ (pl.steps f).flatMap (Duo.book _).block ++ check.map (Duo.rename m)
      return output g (Duo.tape b w) 2
    | "binary" =>
      let w := [Binary.A x,Binary.A nobody] ++ (pl.steps f).flatMap Binary.block ++
        [Binary.A everybody] ++ Binary.test i ++ [Binary.A nobody]
      return output g (w.map Binary.emit) 4 true true
    | "clock" | "fixed" =>
      let w := (pl.steps f).flatMap Periodic.blockAt
      let body := if s.family == "fixed" then Periodic.pad (Periodic.limit n) w else w
      let ops := Periodic.code x [] ++ body ++ Periodic.observe i []
      return output g (ops.map Binary.emit) 6 true true
    | _ => throw "Unknown family"
  throw "Invalid bit"

def main (args : List String) : IO Unit := do
  if args != [] && args != ["--functional"] then throw (IO.userError "Unknown argument")
  let inp ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    match Lean.Json.parse line >>= Lean.fromJson? >>= compileSpec (!args.isEmpty) with
    | .ok x => out.putStrLn (Lean.toJson x).compress
    | .error m => throw (IO.userError m)
    out.flush
