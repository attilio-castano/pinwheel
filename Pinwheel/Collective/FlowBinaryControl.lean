import Pinwheel.Collective.FlowBinaryHalf

/-! An unconditional flip followed by two identical conditional writes
and a three-slot return implements a controlled flip on any two named bits. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

def ignoreBoth (j i : ι) : Mask ι := fun k => !solo j k && !solo i k

def restore (i : ι) := [B nobody,B (solo i),A nobody]

def branch (j i : ι) :=
  let a := trim j (ignoreBoth j i)
  a ++ a ++ restore i

def control (j i : ι) := [A everybody,B nobody] ++ flip i ++ branch j i

def controlled (j i : ι) (x : Mask ι) := if x j then negate i x else x

theorem restored (c : Covers g) : Does g (pack x true) (restore i) (enroll x) := by
  exact ((invert (x:=x) (b:=true) c).thenDo (open_all (m:=solo i) c)).thenDo (close c)

theorem restored_on (c : Covers g) (u : x j = false) (e : j ≠ i) :
    Does g (pack x false) (restore i) (enroll (plus x (solo i))) := by
  have h : seen g (opposite x) (opposite (solo i)) = true :=
    seen_iff.mpr ⟨j,c j,by simp [opposite,u],by simp [opposite,solo,e]⟩
  exact ((open_all (m:=nobody) c).thenDo (union_B c (.inl h))).thenDo (close c)

theorem passed (c : Covers g) (u : x j = true) :
    Does g (pack x b) (branch j i) (enroll x) := by
  have t := accept (b:=b) (m:=ignoreBoth j i) c (.inr u)
  exact (t.thenDo (accept (m:=ignoreBoth j i) c (.inr u))).thenDo (restored c)

theorem erase_i (u : x j = false) :
    cut x (ignoreBoth j i) = cut x (opposite (solo i)) := by
  funext a
  by_cases e : a = j
  · subst a; simp [cut,u]
  simp [cut,opposite,ignoreBoth,solo,beq_eq_false_iff_ne.mpr e]

theorem off (c : Covers g) (u : x j = false) (e : j ≠ i) :
    Does g (pack x (x i)) (branch j i) (enroll (negate i x)) := by
  have r := reject (m:=ignoreBoth j i) c u (by simp [ignoreBoth,solo])
  rw [erase_i u] at r
  cases k : x i
  · have d : cut x (opposite (solo i)) = x := by
      funext a
      by_cases z : a = i
      · subst a; simp [cut,k]
      simp [cut,opposite,solo,beq_eq_false_iff_ne.mpr z]
    have p : negate i x = plus x (solo i) := by
      funext a
      by_cases z : a = i
      · subst a; simp [at_i,k,plus,solo]
      simp [away z,plus,solo,beq_eq_false_iff_ne.mpr z]
    rw [p]
    rw [d] at r
    exact ((accept (m:=ignoreBoth j i) c (.inl rfl)).thenDo r).thenDo (restored_on c u e)
  have d : negate i x = cut x (opposite (solo i)) := by
    funext a
    by_cases z : a = i
    · subst a; simp [at_i,k,cut,opposite,solo]
    simp [away z,cut,opposite,solo,beq_eq_false_iff_ne.mpr z]
  rw [d]
  exact (r.thenDo (accept (m:=ignoreBoth j i) (i:=j) c (.inl rfl))).thenDo (restored c)

theorem controlled_ok (c : Covers g) (e : j ≠ i) :
    Does g (enroll x) (control j i) (enroll (controlled j i x)) := by
  have p := ((start (x:=x) c).thenDo (open_all (m:=nobody) c)).thenDo (toggle (i:=i) c (.inl rfl))
  rw [←at_i] at p
  rw [controlled]
  cases h : x j
  · have k := p.thenDo (off c ((away e).trans h) e)
    rw [twice] at k
    exact k
  exact p.thenDo (passed c ((away e).trans h))

theorem control_size : (control j i).length = 13 := by
  rfl

theorem involution (e : j ≠ i) : controlled j i (controlled j i x) = x := by
  unfold controlled
  cases h : x j <;> simp [away e,h,twice]

end Pinwheel.Collective.Flow.Binary
