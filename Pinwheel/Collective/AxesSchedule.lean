import Pinwheel.Collective.AxesCorner

/-! The same odd vote and a sufficient program at the proven minimum of data columns. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Layers (cube member)
open Rectangle (Spans)
open Coincidence (Filters Enough)
variable {g : Label → Label} {t : Label → Bool}

def cost (d e : Nat) := 2*(2^d-1+(2^e-1))

def w (d e : Nat) := 2^d+2^e-1

theorem counts : Coincidence.size (banks d e) = cost d e := by
  simp only [Coincidence.size,banks,List.length_append,odd,even,List.length_map,length,cost,
    Nat.two_mul]

theorem solution (p : 0 < d) (q : 0 < e) :
    Fixed d e (schedule d e).first ∧ Works (d+e) (schedule d e) ∧
    Enough (d+e) (alphabet d e) [schedule d e] ∧ Coincidence.size (schedule d e) = cost d e := by
  rw [schedule]
  split
  · have a : d = 1 := by omega
    have b : e = 1 := by omega
    subst d e
    exact ⟨earlyLaw,tinyWorks,tinyFits,by decide⟩
  exact ⟨earlyLaw,works (by omega),fits,counts⟩

theorem optimal (p : 0 < d) (q : 0 < e) {f : Label → Bool} {u : Bool}
    (s : Works (d+e) b) (a : Coded (d+e) ((fun _ => u)::(fs++[f])) b)
    (h : ∀ x y : Label, x.length = d+e → y.length = d+e →
      active b.first x y = active (schedule d e).first x y) :
    (alphabet d e).length ≤ fs.length := by
  rw [alphabetSize]
  apply realColumns p q _ a s
  intro x y b v
  exact (h _ _ b v).trans ((solution p q).1 _ _ b v)

theorem tinyLate (a : x.length = 2) (b : y.length = 2) :
    active tiny.last x y = late 1 x y := by
  obtain ⟨i,j,rfl⟩ := sizeTwo a
  obtain ⟨p,q,rfl⟩ := sizeTwo b
  simp [tiny,active,Box.holds]
  cases i <;> cases j <;> cases p <;> cases q <;> rfl

theorem lateSame (p : 0 < d) (q : 0 < e) (a : x.length = d+e) (b : y.length = d+e) :
    active (schedule d e).last x y = late d x y := by
  rw [schedule]
  split
  · have h : d = 1 := by omega
    have t : e = 1 := by omega
    subst d e
    exact tinyLate a b
  exact lateLaw (by omega) a b

end Pinwheel.Collective.Axes
