import Pinwheel.Collective.FiveReturns

/-! The total E price up to translation is the entire obstruction for
five reversible rows. A single reversible prefix changes every other detail. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n : Nat} {x y : SetOf n} {c : Int} {w : Word n}
variable {f g : Op} {a b : Fee} {h j : SetOf n → Op} {p q : SetOf n → Fee}

def Profile (r : SetOf n → Int) :=
  ∃ (w : Word n) (d : Int), Returns w ∧ ∀ x, r x = d + (price w x : Int)

def totalE (p : SetOf n → Fee) (x : SetOf n) := (p x).sum true

theorem redirect (lib : Index.Complete 24) (hj : Reversible j) (hh : Reversible h)
    (word : Program j q) (same : ∀ x, totalE p x - totalE q x = c) :
    Program h p := by
  obtain ⟨v,first⟩ := Classical.axiomOfChoice
    (fun x => correctBefore (hj x) (hh x) (q x) (p x))
  obtain ⟨d,ok⟩ := Classical.axiomOfChoice first
  have balance : Common d c := fun x => (ok x).2.2.2.trans (same x)
  have run := (programCommon lib (fun x => (ok x).1) balance).seq word
  have m : (fun x => j x ∘ v x) = h := funext fun x => (ok x).2.1
  have f : (fun x => d x + (q x).via (v x)) = p := funext fun x => (ok x).2.2.1
  rwa [m,f] at run

theorem necessary (hh : Reversible h) (ok : Program h p) :
    Profile (totalE p) := by
  obtain ⟨v,d,all⟩ := ok
  refine ⟨v,-(5*d true),fun x => Choice.perm (all x) (hh x),fun x => ?_⟩
  have atX := Choice.total_price (all x) true
  unfold totalE price
  omega

theorem law (lib : Index.Complete 24) (hh : Reversible h) :
    Program h p ↔ Profile (totalE p) := by
  refine ⟨necessary hh,?_⟩
  rintro ⟨v,c,ok,sum⟩
  obtain ⟨j,hj,runs⟩ := real ok
  apply redirect lib hj hh runs (c := c)
  intro x
  rw [sum]
  simp [totalE,cost ok]

end Pinwheel.Collective.Five
