import Pinwheel.Collective.CancelAttendance

/-! A bilateral proposal with independent willingness at each endpoint. A negative answer preserves both parties. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

structure Bid (ι : Type) where
  l : ι
  r : ι
  distinct : l ≠ r
  yesL : Bool
  yesR : Bool

variable [DecidableEq ι] {e : Bid ι}

def Bid.offer (e : Bid ι) (i : ι) : Offer :=
  if i = e.l ∧ e.yesL then .left else if i = e.r ∧ e.yesR then .right else .silent

def Bid.op (e : Bid ι) := duel e.offer
def Bid.both (e : Bid ι) (xs : List ι) :=
  e.yesL && decide (e.l ∈ xs) && e.yesR && decide (e.r ∈ xs)
def Bid.leave (e : Bid ι) (xs : List ι) := if e.both xs then trim e.l e.r xs else xs

theorem Bid.ready : e.both xs = true ↔
    e.yesL = true ∧ e.l ∈ xs ∧ e.yesR = true ∧ e.r ∈ xs := by
  simp [both,and_assoc]

theorem Bid.mutual (e : Bid ι) (i j : ι) :
    arrow e.op i j = true ↔ e.yesL = true ∧ e.yesR = true ∧ names e.l e.r i j := by
  rw [op,links]
  have := e.distinct
  unfold offer names
  grind

theorem Bid.agree (q : e.both xs = true) : Edge e.op xs e.l e.r := by
  obtain ⟨a,b,c,d⟩ := ready.mp q
  refine ⟨b,d,e.distinct,?_,?_⟩
  · intro i _
    change e.offer i ≠ .silent ↔ _
    simp [offer,a,c]
    grind
  intro i _ j _
  rw [Bid.mutual]
  simp [a,c,names]

theorem Bid.pass (q : e.both xs = false) : quiet e.op xs := by
  intro i a j b
  rw [←Bool.not_eq_true,Bid.mutual]
  have := mt ready.mpr (Bool.eq_false_iff.mp q)
  unfold names
  grind

theorem Bid.test (e : Bid ι) (xs : List ι) : accept (send e.op xs) = e.both xs := by
  cases h : e.both xs
  · exact Bool.eq_false_iff.mpr (fun q => (accepted _ _).mp q (pass h))
  apply (accepted _ _).mpr
  have := agree h
  intro x
  have a := (this.links _ this.a _ this.b).mpr (.inl ⟨rfl,rfl⟩)
  change quiet e.op xs at x
  rw [x _ this.a _ this.b] at a
  contradiction

theorem Bid.progress (e : Bid ι) (xs : List ι) : stage e.op xs = e.leave xs := by
  rw [leave]
  split
  · rename_i q
    exact (agree q).remove
  exact fixed (pass (Bool.eq_false_iff.mpr (by assumption)))

end Pinwheel.Collective.Cancel
