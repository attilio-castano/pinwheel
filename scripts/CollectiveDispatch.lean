import Pinwheel.Collective.DispatchLayout
import Lean.Data.Json

/-! Replay the dispatcher compiler on supplied prices, scores and checks.
Emit the projection of the joint action list and check it against the
independently computed per-site jobs. No roster sort or score oracle. -/
open Pinwheel.Collective Dispatch

private structure Publication where
  width : Nat
  signal : Nat
  tests : Array (Option Nat)
  deriving Lean.FromJson

private structure Input where
  score_bits : Nat
  scores : Array (Array Nat)
  prices : Array (Option Nat)
  gates : List Publication
  enabled : Array Bool
  select : Array Bool
  policy : String
  deriving Lean.FromJson

private def publication (n : Nat) (p : Publication) : Except String (Gate n) := do
  if p.tests.size != n || p.signal >= 2^p.width then throw "Invalid publication"
  for t in p.tests do
    if let some v := t then
      if v >= 2^p.width then throw "Mask wider than publication"
  return {
    word := Listen.encode p.width p.signal
    test := fun i => (p.tests[i.val]?.join).map (Listen.encode p.width)
    size := by
      intro i cs h
      cases a : p.tests[i.val]?.join <;> simp [a] at h
      rw [←h,binary_length,binary_length] }

private def make (v : Input) (positive : 0 < v.score_bits) :
    Except String (Dispatch.Session v.scores.size v.score_bits) := do
  let n := v.scores.size
  let m := v.prices.size
  let q := 2^v.score_bits
  if v.enabled.size != n || v.select.size != m then throw "Wrong number of owners"
  for row in v.scores do
    if row.size != m || row.any (· >= q) then throw "Wrong number or width of scores"
  for r in v.prices do
    if let some y := r then
      if y > q then throw "Price out of range"
  let pick := fun j => v.select[j]?.getD false
  return {
    enabled := fun i => v.enabled[i.val]?.getD false
    gates := ← v.gates.mapM (publication n)
    jobs := m
    scores := fun i j =>
      let z := v.scores[i.val][j]?.getD 0
      ⟨z%q,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    plan := fun j => v.prices[j]?.join.map (fun r => ⟨r%(q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)
    format := Dispatch.layout n v.score_bits pick
    select := pick
    ok := assembled positive }

private def encodePair (p : Duplex.Pair) := p.left.toNat + 2*p.right.toNat

private def packet (s : Opportunity.Stroke) :=
  let offer := match s.give with
    | .silent => 0
    | .left => 1
    | .right => 2
  offer + 4*encodePair s.drop + 16*encodePair s.keep

private def emit (v : Input) : Except String Lean.Json := do
  if h : 0 < v.score_bits then
    let u ← make v h
    let work := u.work
    let policy := v.policy.toList.toArray
    if policy.size != Dispatch.count u.select 0 u.jobs + 1 ||
        policy.any (fun c => c != '0' && c != '1') then throw "Wrong policy"
    let mut localWords := #[]
    for i in u.members do
      let joint := work.map (Opportunity.atSite i)
      let jobs := ownGates i 0 u.gates ++ ownJobs i u.format u.scores u.plan u.gates.length 0 u.jobs
      let individual := Opportunity.first (u.start i) :: jobs.flatMap Opportunity.compile
      if joint != individual then throw "Inconsistent projection"
      localWords := localWords.push (joint.map packet)
    let controls := u.tests 0
    let shift := u.shift
    let positions := List.range u.contacts
    let table := (List.range (u.contacts+1)).map fun k =>
      decide (shift ≤ k ∧ policy[k-shift]? = some '1')
    return Lean.Json.mkObj [
      ("sites",Lean.toJson localWords),
      ("select",Lean.toJson (positions.map fun i => encodePair (controls (12*i)))),
      ("policy",Lean.toJson table)]
  else throw "Nonpositive score width"

def main : IO Unit := do
  let src ← (← IO.getStdin).readToEnd
  match Lean.Json.parse src >>= Lean.fromJson? (α := List Input) with
  | .error reason => throw (IO.userError reason)
  | .ok inputs =>
    for v in inputs do
      match emit v with
      | .error reason => throw (IO.userError reason)
      | .ok z => IO.println z.compress
