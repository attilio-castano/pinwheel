import Pinwheel.Collective.FlowBinaryStep

/-! A conditional write and a nondestructive OR. No participant is
reserved for the flag. All sites still encode their own bit. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}
  [DecidableEq ι] {l : List ι}

def trim (i : ι) (m : Mask ι) := [A (solo i),A everybody,B m]

def test (i : ι) := B nobody :: trim i (opposite (solo i))

def sweep (l : List ι) := l.flatMap test

theorem accept (c : Covers g) (k : b = false ∨ x i = true) :
    Does g (pack x b) (trim i m) (pack x true) := by
  have d : b = false ∨ seen g (opposite x) (solo i) = false := by
    rw [solo_seen c]
    simpa [opposite]
  exact ((release c d).thenDo (start c)).thenDo (open_all c)

theorem reject_at (a : Mask ι) (c : Covers g) (x' : x i = false) (e : m i = false) :
    Does g (pack x true) [A (solo i),A a,B m] (pack (cut x m) false) := by
  have d : seen g (opposite x) (solo i) = true := by rw [solo_seen c]; simp [opposite,x']
  have t : seen g (plus x (solo i)) (opposite m) = true :=
    seen_iff.mpr ⟨i,c i,by simp [plus,solo],by simp [opposite,e]⟩
  have j : cut (plus x (solo i)) m = cut x m := by
    funext l
    by_cases k : l = i
    · subst l; simp [cut,e]
    simp [cut,plus,solo,beq_eq_false_iff_ne.mpr k]
  have p := select c t
  rw [j] at p
  exact ((grow c d).thenDo (release (m:=a) c (.inl rfl))).thenDo p

theorem reject (c : Covers g) (x' : x i = false) (e : m i = false) :
    Does g (pack x true) (trim i m) (pack (cut x m) false) :=
  reject_at everybody c x' e

theorem add (c : Covers g) : Does g (pack x b) (test i) (pack x (b || x i)) := by
  have p := invert (x:=x) (b:=b) c
  by_cases k : b = true ∨ x i = true
  · have a : (b || x i) = true := by grind
    rw [a]
    exact p.thenDo (accept (m:=opposite (solo i)) c (by grind))
  have e : x i = false := by grind
  have t : cut x (opposite (solo i)) = x := by
    funext j
    by_cases l : j = i
    · subst j; simp [cut,e]
    simp [cut,opposite,solo,beq_eq_false_iff_ne.mpr l]
  have r := reject (m:=opposite (solo i)) c e (by simp [solo,opposite])
  rw [t] at r
  have a : b = false := by grind
  rw [a] at p
  rw [a,e]
  exact p.thenDo r

theorem fold (c : Covers g) : Does g (pack x b) (sweep l) (pack x (b || l.any x)) := by
  induction l generalizing b
  · rw [List.any_nil,Bool.or_false]; exact Moves.nil
  rename_i i l ih
  rw [sweep,List.flatMap_cons,List.any_cons,←Bool.or_assoc]
  exact (add c).thenDo ih

theorem sweep_size : (sweep l).length = 4*l.length := by
  induction l
  · rfl
  rename_i i l ih
  rw [sweep,List.flatMap_cons,List.length_append,List.length_cons,←sweep,ih]
  change 4 + 4*l.length = _
  omega

end Pinwheel.Collective.Flow.Binary
