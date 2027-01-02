import Pinwheel.Collective.FiveSymmetry
import PinwheelWitness.OrderPrice

/-! Compute the coaccessible part of the rate atlas, merge rows
with equal observations and futures, then price all ordered suffixes.
Only the resulting packed integers enter the kernel check. -/
namespace Pinwheel.Collective.Five

open Feedback Feedback.Index Feedback.Rate

open OrderPrice (pack)

/-- Mark the rows that can reach the start without collisions. -/
def useful (a : Atlas) : Array Nat := Id.run do
  let mut ok := Array.replicate a.n 0
  for i in [:a.n] do
    if (a.row i).isPerm wide then ok := ok.set! i 1
  for _ in [:a.n] do
    let mut grew := false
    for i in [:a.n] do
      if ok[i]! == 0 then
        for s in [false,true] do
          if (action [s] (a.row i)).Nodup ∧ ok[a.target i s]! ≠ 0 then
            ok := ok.set! i 2
            grew := true
    unless grew do break
  return ok

def refineLabels (a : Atlas) : Array Nat × Array Nat := Id.run do
  let base := useful a
  let mut old := base
  let mut records := #[]
  for _ in [:a.n] do
    let mut ids : Std.HashMap Nat Nat := ∅
    let mut fresh := Array.replicate a.n 0
    records := #[0]
    for i in [:a.n] do
      if base[i]! == 0 then continue
      let mut code := 0
      for s in [false,true] do
        if (action [s] (a.row i)).Nodup then
          let j := old[a.target i s]!
          if j != 0 then
            let bill := total true (a.row i) [s]
            code := code + ((j+64*bill) <<< (9*s.toNat))
      let key := code*2 + base[i]!
      unless ids.contains key do
        ids := ids.insert key records.size
        records := records.push code
      fresh := fresh.set! i (ids.getD key 0)
    if old == fresh then break
    old := fresh
  return (old,records)

/-- Distances are biased by four. Zero is reserved for infinity. -/
def suffixMachine (a : Atlas) : Machine := Id.run do
  let (labels, records) := refineLabels a
  let m := records.size
  let mut edges := #[]
  for i in [1:m] do
    for j in [1:m] do
      for (s,t) in [(0,0),(0,1),(1,1)] do
        let x := records[i]! >>> (9*s)
        let y := records[j]! >>> (9*t)
        if x%64 != 0 && y%64 != 0 then
          edges := edges.push (m*i+j,m*(x%64)+y%64,x/64%8,y/64%8)
  let mut data := (Array.replicate (m*m) 0).set! (m+1) 4
  for _ in [:m*m] do
    let mut changed := false
    for (i,j,x,y) in edges do
      if data[j]! != 0 then
        let d := data[j]!+x-y
        if data[i]! == 0 || d < data[i]! then
          data := data.set! i d
          changed := true
    unless changed do break
  return ⟨m-1,pack 6 labels,pack 18 records,pack 4 data⟩

elab "five_machine%" : term => do
  let m := suffixMachine fiveRows
  return Lean.mkApp4 (Lean.mkConst ``Machine.mk)
    (Lean.mkRawNatLit m.n) (Lean.mkRawNatLit m.labels)
    (Lean.mkRawNatLit m.cells) (Lean.mkRawNatLit m.floors)

set_option maxHeartbeats 8000000 in
def machine : Machine := five_machine%

theorem labels : machine.n = 59 := rfl

set_option maxRecDepth 50000 in
theorem matchesRows : Matches machine fiveRows := by
  unfold Matches
  decide +kernel

local instance (p : Machine) (i j : Nat) (s t : Bool) : Decidable (Safe p i j s t) := by
  unfold Safe
  infer_instance

set_option maxRecDepth 50000 in
theorem sound : Sound machine := by
  refine ⟨by decide,by decide +kernel,?_⟩
  unfold Checked
  decide +kernel

end Pinwheel.Collective.Five
