import Pinwheel.Collective.FlowPacket
import Pinwheel.Collective.FlowLabels
import Pinwheel.Collective.FlowSchedule
import Pinwheel.Collective.FlowCoreTable
import Pinwheel.Collective.FlowProgramTable
import Pinwheel.Collective.FlowDuoBook
import Pinwheel.Collective.FlowPolicyCode
import Pinwheel.Collective.FlowReused
import Pinwheel.Collective.FlowReadBit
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

private structure Day where
  enabled : Bool
  objections : Nat
  retain : Nat
  deriving Lean.FromJson

private structure Agenda where
  n : Nat
  dates : List Day
  fallback : Nat
  deriving Lean.FromJson

private structure Queue where
  marks : Nat
  vetoes : Array Nat
  rows : Array Nat
  deriving Lean.FromJson

private structure Interaction where
  family : String
  n : Nat
  bit : Nat
  wait : Nat
  x : Nat
  agenda : List Agenda
  fields : List (Bool × Nat)
  tree : List Nat
  queue : Option Queue
  values : Array Nat
  phases : Array Nat
  deriving Lean.FromJson

private def agendaAt {ι : Type} (idx : ι → Nat) (l : Agenda) :=
  l.dates.map fun t => Silence.Date.mk t.enabled
    (fun i => t.objections.testBit (idx i)) (fun i => t.retain.testBit (idx i))

private def agendaCode {ι : Type} (g : List ι) (c : Covers g)
    (idx : ι → Nat) (d : Agenda) : List Agenda → List (Action (Option ι))
  | [] => (Library.scan g (fun i => d.fallback.testBit (idx i)) (agendaAt idx d)).code
  | r::rs =>
    (Library.calendar c (fun i => d.fallback.testBit (idx i)) (agendaAt idx d)).code ++
    agendaCode g c idx r rs

private def election (u : Interaction) : Except String Out := do
  let some [p] := Choice.Tree.read [] u.tree | throw "Invalid priority tree"
  if p.width != u.n then throw "Mismatched tree width"
  let d::ds := u.agenda | throw "Missing calendar"
  let x (i : p.Site) := u.x.testBit (p.label i)
  let k := u.fields.map fun f => (f.1,fun i => f.2.testBit (p.label i))
  let w := (Library.elect p.plan x k).code ++ agendaCode p.rule.jobs p.rule.full p.label d ds
  return output (Silence.group p.rule.jobs) w 1 false true

private def compileQueue (u : Interaction) : Except String Out := do
  let some q := u.queue | throw "No queue"
  let n := u.n
  if q.rows.size != n || q.vetoes.size != n then throw "Wrong queue width"
  let a := q.marks.testBit
  let b (i j : Nat) := (q.vetoes[i]?.getD 0).testBit j
  let e (i j : Nat) := (q.rows[i]?.getD 0).testBit j
  let g := List.finRange n
  let sites := Repair.group n
  if u.family == "appointment" then
    let [d] := u.agenda | throw "Expected one agenda"
    let w := Library.appointment a b e (fun (i : Fin n) => d.fallback.testBit i.val)
      (agendaAt Fin.val d)
    return output sites w.code 1 false true
  if h : u.bit < n then
    if u.family == "repair" then
      return output sites (Library.repair n a b e).code (n-u.bit) false
    if n > 4 || u.values.size != 2^n || u.values.any (· >= 2^n) then throw "Invalid lookup"
    let f (z : SetOf n) (i : Fin n) := u.values[number g Fin.val z]!.testBit i.val
    return output sites (Library.chain a b e f ⟨u.bit,h⟩).code 6 true true
  throw "Unknown job"

private def phase : Nat → Except String Phase
  | 0 => .ok .live
  | 4 => .ok .a4
  | 5 => .ok .a5
  | 6 => .ok .b6
  | 7 => .ok .b7
  | _ => .error "Invalid phase"

private def interaction (u : Interaction) : Except String Out := do
  let n := u.n
  if n == 0 || n > 512 || u.wait > 6000 || u.agenda.any (·.n != n) then
    throw "Invalid dimensions"
  match u.family with
  | "meeting" => election u
  | "repair" | "chain" | "appointment" => compileQueue u
  | "delay" =>
    if u.bit > 1 then throw "Need one bit"
    return output Readout.PairCode.pair (Readout.PairCode.program (u.bit == 1) u.wait) 1 false
  | "capture" =>
    if u.phases.size != n then throw "Wrong phase count"
    let states ← u.phases.mapM phase
    let g := List.finRange n
    let z (i : Fin n) := states[i.val]?.getD .live
    return output (Capture.rack g) (Capture.session g z u.wait) 0
  | _ => throw "Unknown interaction"

private def compileRequest (functional : Bool) (v : Lean.Json) : Except String Out :=
  if (v.getObjVal? "tree").isOk then Lean.fromJson? v >>= interaction
  else Lean.fromJson? v >>= compileSpec functional

def main (args : List String) : IO Unit := do
  if args != [] && args != ["--functional"] then throw (IO.userError "Unknown argument")
  let inp ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← inp.getLine
    if line.isEmpty then break
    match Lean.Json.parse line >>= compileRequest (!args.isEmpty) with
    | .ok x => out.putStrLn (Lean.toJson x).compress
    | .error m => throw (IO.userError m)
    out.flush
