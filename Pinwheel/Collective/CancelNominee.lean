import Pinwheel.Collective.CancelMenus

/-! The query specifies just a triple and asks whether one named member survives. The description is fixed before this query. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

open Rounds (fact)
open Pointer (permute choices positive)

def identifies (xs : List ι) (f : List (Action ι) → Fin m → Fin 2) :=
  ∀ w v, duels w → duels v → Small w xs → Small v xs →
    w.length = worst xs.length → v.length = worst xs.length → f w = f v →
    ∀ x y z, Triple xs x y z → (z ∈ run w [x,y,z] ↔ z ∈ run v [x,y,z])

omit [DecidableEq ι] in
theorem nominee (h : Small w xs) (d : Triple xs x y z) :
    z ∈ run w [x,y,z] ↔ first w x y z := by
  rw [←h.winner d]
  have a := (h.restrict d.sub).count d.nod
  simp at a
  obtain ⟨i,e⟩ := List.length_eq_one_iff.mp a
  simp [e,eq_comm]

omit [DecidableEq ι] in
theorem identifies.lower (nod : xs.Nodup) (len : 2 ≤ xs.length)
    {f : List (Action ι) → Fin m → Fin 2} (d : identifies xs f) : menus xs.length ≤ 2^m := by
  classical
  let word (i : Fin (menus xs.length)) :=
    Classical.choose (compress (available nod i).2 nod len)
  have ok (i : Fin (menus xs.length)) : duels (word i) ∧ (word i).length = worst xs.length ∧
      Small (word i) xs ∧ ∀ ys ⊆ xs, ys.Nodup → run (serial xs i) ys = run (word i) ys :=
    Classical.choose_spec (compress (available nod i).2 nod len)
  apply Rounds.bitCost (p:=1) (fun i => f (word i))
  intro i j eq
  obtain ⟨a,t,h,p⟩ := ok i
  obtain ⟨b,s,g,q⟩ := ok j
  apply separateRows nod
  intro x y z tri
  have c := d _ _ a b h g t s eq x y z tri
  rw [←nominee (available nod i).2 tri,←nominee (available nod j).2 tri,p _ tri.sub tri.nod,q _ tri.sub tri.nod]
  exact c

end Pinwheel.Collective.Cancel
