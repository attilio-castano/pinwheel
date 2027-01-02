import Pinwheel.Collective.FlowDateDelay
import Pinwheel.Collective.FlowDateMex

/-! A depth-independent bound for a network of continuously waiting gates. -/
namespace Pinwheel.Collective.Flow.Date

open Line

variable {p d b e m k t a j : Nat} {l : List Nat} {f : Nat → Nat → Prop}

def Window (p b e k t : Nat) := p*k ≤ t ∧ t ≤ p*k + b + e*k

/-- The input events are the pulses of the given dates. Two sources may coincide. -/
def Labels (l : List Nat) (f : Nat → Nat → Prop) := ∀ j, j ∈ l ↔ ∃ a, f j a

def Margin (b e : Nat) (f : Nat → Nat → Prop) := ∀ j a, f j a → a ≤ b+e*j+e

/-- Arrival t is normalized by subtracting the fixed stage offset. -/
inductive Run (p d b e : Nat) : Nat → Nat → Prop where
  | leaf {k a : Nat} (h : a ≤ b) : Run p d b e k (p*k+a)
  | gate {l : List Nat} {f : Nat → Nat → Prop} {t : Nat} (labels : Labels l f) (limit : b+e*mex l ≤ d)
      (source : Nat → Nat → Nat)
      (inputs : ∀ j a, f j a → Run p d b e j (source j a))
      (wire : ∀ j a, f j a → source j a ≤ p*j+a ∧ p*j+a ≤ source j a+e)
      (time : Least (Clear p d f) (d+t)) :
      Run p d b e (mex l) t

theorem deliver (u : 2*d < p) (labels : Labels l f)
    (link : Margin b e f) (lim : b+e*mex l ≤ d) :
    ∃ t, Least (Clear p d f) (d+t) ∧ Window p b e (mex l) t := by
  have n : ∀ a, ¬f (mex l) a := fun a y => avoids ((labels _).mpr ⟨a,y⟩)
  have y : ∀ j < mex l, ∃ a, f j a := fun j h => (labels j).mp (prior h)
  obtain ⟨a,h,s⟩ := bounded u n y link lim
  refine ⟨p*mex l+a,?_,by unfold Window; omega⟩
  rwa [show d+(p*mex l+a) = p*mex l+d+a by omega]

theorem safe (u : 2*d < p) (r : Run p d b e k t) : Window p b e k t := by
  induction r
  · unfold Window; omega
  rename_i l f t h limit source inputs wire time ih
  have z : Margin b e f := by
    intro j a q
    have v := ih j a q
    have x := wire j a q
    unfold Window at v
    omega
  obtain ⟨t',w,h'⟩ := deliver u h z limit
  have eq : t' = t := Nat.add_left_cancel (w.unique time)
  exact eq ▸ h'

theorem extend (u : 2*d < p) (labels : Labels l f)
    (small : b+e*l.length ≤ d) (source : Nat → Nat → Nat)
    (inputs : ∀ j a, f j a → Run p d b e j (source j a))
    (wire : ∀ j a, f j a → source j a ≤ p*j+a ∧ p*j+a ≤ source j a+e) :
    ∃ t, Run p d b e (mex l) t := by
  have q := Nat.mul_le_mul_left e (bound (l:=l))
  have z : Margin b e f := by
    intro j a h
    have x := (safe u (inputs j a h)).2
    have y := wire j a h
    omega
  have v : b+e*mex l ≤ d := by omega
  obtain ⟨t,s,_⟩ := deliver u labels z v
  exact ⟨t,.gate labels v source inputs wire s⟩

end Pinwheel.Collective.Flow.Date
