import Pinwheel.Collective.FlowBinarySweep

/-! The two-slot flip is a partial instruction. Its exceptional case
at zero is what makes a reversible point exchange possible. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

def negate (i : ι) (x : Mask ι) : Mask ι := fun j => x j ^^ solo i j

def flip (i : ι) := [A (solo i),B (opposite (solo i))]

def turn (i : ι) := [A everybody,B nobody] ++ flip i ++ [A nobody]

theorem at_i : negate i x i = !x i := by
  simp [negate,solo]

theorem away (h : j ≠ i) : negate i x j = x j := by
  simp [negate,solo,beq_eq_false_iff_ne.mpr h]

theorem twice : negate i (negate i x) = x := by
  funext j
  simp [negate]

theorem unit : negate i nobody = solo i := by
  funext j
  simp [negate,nobody]

theorem unit_back : negate i (solo i) = nobody := by
  rw [←unit,twice]

theorem toggle (c : Covers g) (ok : b = true ∨ x i = true) :
    Does g (pack x b) (flip i) (pack (negate i x) (!x i)) := by
  cases h : x i
  · have t : b = true := by grind
    subst b
    have p : seen g (opposite x) (solo i) = true := by rw [solo_seen c]; simp [opposite,h]
    have q : negate i x = plus x (solo i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [at_i,h,plus,solo]
      simp [away e,plus,solo,beq_eq_false_iff_ne.mpr e]
    rw [q]
    exact (grow c p).thenDo (open_all c)
  have t : seen g (opposite x) (solo i) = false := by rw [solo_seen c]; simp [opposite,h]
  have r : seen g x (opposite (opposite (solo i))) = true := by rw [double,solo_seen c,h]
  have q : negate i x = cut x (opposite (solo i)) := by
    funext j
    by_cases e : j = i
    · subst j; simp [at_i,h,cut,opposite,solo]
    simp [away e,cut,opposite,solo,beq_eq_false_iff_ne.mpr e]
  rw [q]
  exact (release c (.inr t)).thenDo (select c r)

theorem exception (c : Covers g) :
    Does g (pack nobody false) (flip i) (pack nobody true) := by
  have k : enroll (nobody : Mask ι) = pack nobody false := rfl
  have p := release (x:=nobody) (m:=solo i) (b:=false) c (.inl rfl)
  rw [k] at p
  exact p.thenDo (open_all c)

theorem negated (c : Covers g) : Does g (enroll x) (turn i) (enroll (negate i x)) := by
  exact (((start c).thenDo (open_all c)).thenDo (toggle c (.inl rfl))).thenDo (close c)

end Pinwheel.Collective.Flow.Binary
