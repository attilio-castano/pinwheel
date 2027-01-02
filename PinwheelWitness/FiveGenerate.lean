import Pinwheel.Collective.FiveBook
import PinwheelWitness.FiveMachine

/-! Generate the closure proposed to the checker. Its reachable
portion and all destination links are untrusted. -/
namespace Pinwheel.Collective.Five

def line (x : State) (s : Bool) :=
  x.atSlot s none + 64*x.atSlot s (some 0) +
  4096*x.atSlot s (some 1) + 262144*x.atSlot s (some 2)

def code (x : State) :=
  line x false + (line x true <<< 24) + (x.spent.toNat <<< 48)

/-- Pick one representative of an orbit, retaining the route to it. -/
def canonical (x : State) : Nat × Nat := Id.run do
  let mut best := (code x,0)
  for r in [1:6] do
    let y := code (rename ⟨r%6,by omega⟩ x)
    if y < best.1 then best := (y,r)
  return best

def closure (p : Machine) (limit : Nat) : Array Nat := Id.run do
  let mut rows := #[code initial]
  let mut ids : Std.HashMap Nat Nat := ∅
  ids := ids.insert (code initial) 0
  for i in [:limit] do
    if i == rows.size then break
    let mut d := rows[i]!
    let x := unpack d
    for a in [:9] do
      let g := column ⟨a%9,by omega⟩
      if eligible p x g then
        let (y,r) := canonical (change p x g)
        unless ids.contains y do
          ids := ids.insert y rows.size
          rows := rows.push y
        let link := ids.getD y 0 + (r <<< 17)
        d := d + (link <<< (49+20*a))
    rows := rows.set! i d
  return rows

/-- Keep shifts local to small blocks. The row checker only
uses the resulting function, so no tree invariant is needed. -/
inductive Pages where
  | leaf (base bits : Nat)
  | split (cut : Nat) (left right : Pages)

def Pages.get : Pages → Nat → Nat
  | .leaf base data, i => (data >>> (229*(i-base))) % (1 <<< 229)
  | .split cut l r, i => if i < cut then l.get i else r.get i

def pages (rows : Array Nat) (lo hi : Nat) : Nat → Lean.Expr
  | 0 => Lean.mkApp2 (Lean.mkConst ``Pages.leaf) (Lean.mkRawNatLit lo)
      (Lean.mkRawNatLit (Feedback.OrderPrice.pack 229 (rows.extract lo hi)))
  | k+1 =>
    let mid := (lo+hi)/2
    Lean.mkApp3 (Lean.mkConst ``Pages.split) (Lean.mkRawNatLit mid)
      (pages rows lo mid k) (pages rows mid hi k)

elab "five_book% " limit:num depth:num : term => do
  let rows := closure machine limit.getNat
  let table := pages rows 0 rows.size depth.getNat
  return Lean.mkApp2 (Lean.mkConst ``Book.mk) (Lean.mkRawNatLit rows.size)
    (Lean.mkApp (Lean.mkConst ``Pages.get) table)

end Pinwheel.Collective.Five
