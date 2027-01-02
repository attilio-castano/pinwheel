import Lean
import Pinwheel.Collective.OrderPrice
import PinwheelWitness.Rates

/-! The quotient and price search supplies three small integers
per edge. The proofs check the packed data independently. -/
namespace Pinwheel.Collective.Feedback.OrderPrice

open Rate Index

/-- Merge rows with identical observations and futures. -/
def compress (r : Atlas) : Array Nat × Array Nat := Id.run do
  let mut old := Array.replicate r.n 0
  let mut records := #[]
  for _ in [:r.n] do
    let mut ids : Std.HashMap Nat Nat := ∅
    let mut labels := #[]
    records := #[]
    for i in [:r.n] do
      let mut code := 0
      for b in [false,true] do
        if (action [b] (r.row i)).Nodup then
          let out := old[r.target i b]! + 1
          let fee := total true (r.row i) [b]
          code := code + ((out+256*fee) <<< (11*b.toNat))
      unless ids.contains code do
        ids := ids.insert code records.size
        records := records.push code
      labels := labels.push (ids.getD code 0)
    if labels == old then break
    old := labels
  return (old,records)

def pack (k : Nat) (xs : Array Nat) :=
  xs.foldr (fun x acc => (acc <<< k) + x) 0

/-- Longest path relaxation on pairs of labels, with the cost
equal to the excess of high over low. -/
def price (r : Atlas) : OrderPrice := Id.run do
  let (labels, records) := compress r
  let n := records.size
  let mut edges := #[]
  for i in [:n] do
    for j in [:n] do
      for (a,b) in [(0,0),(0,1),(1,1)] do
        let l := records[i]! >>> (11*a)
        let h := records[j]! >>> (11*b)
        if l%256 != 0 && h%256 != 0 then
          let k := n*(l%256-1)+(h%256-1)
          edges := edges.push (n*i+j,k,h/256%8,l/256%8)
  let mut table := Array.replicate (n*n) 0
  for _ in [:n*n] do
    let mut change := false
    for (i,j,h,l) in edges do
      let v := table[i]!+h-l
      if table[j]! < v then
        table := table.set! j v
        change := true
    unless change do break
  return ⟨n,pack 7 labels,pack 22 records,pack 3 table⟩

elab "order_graph%" : term => do
  let p := price fiveRows
  return Lean.mkApp4 (Lean.mkConst ``OrderPrice.mk)
    (Lean.mkRawNatLit p.n) (Lean.mkRawNatLit p.labels)
    (Lean.mkRawNatLit p.turns) (Lean.mkRawNatLit p.prices)

set_option maxHeartbeats 5000000 in
def witness : OrderPrice := order_graph%

theorem size : witness.n = 83 := rfl

set_option maxRecDepth 50000 in
theorem fit : witness.Fits fiveRows := by
  unfold Fits
  decide +kernel

set_option maxRecDepth 50000 in
theorem checked : witness.Checked := by
  unfold Checked
  decide +kernel

theorem five {u v : Word} (ordered : Below u v)
    (lo : (action u wide).Perm wide) (hi : (action v wide).Perm wide) :
    total true wide v ≤ total true wide u := by
  exact monotone fiveVerified fit checked (i := 0)
    ⟨by decide, by decide +kernel⟩ (by decide) ordered lo hi

end Pinwheel.Collective.Feedback.OrderPrice
