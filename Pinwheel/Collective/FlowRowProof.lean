import Pinwheel.Collective.FlowRowPlan

/-! Check five local laws and a size budget once per library.
Conjugation, elimination and their bounds are independent of its syntax. -/
namespace Pinwheel.Collective.Flow.Row

open Duplex Screen

variable {ι C : Type} {g : List ι} {x y d : Mask ι} {m : Bool} {p : Nat}
  [DecidableEq ι] [DecidableEq (Mask ι)] {l : Library ι C} {emit : C → Action ι}

omit [DecidableEq ι] [DecidableEq (Mask ι)] in
theorem thenDo {s : Pool ι} {u w : List C} :
    run emit g s (u++w) = run emit g (run emit g s u) w := by
  simp only [run,List.map_append,finish_append]

theorem Correct.all_spec (a : Correct l g emit) (c : Covers g) :
    run emit g (enroll x) (l.allBits g) = enroll (InPlace.swap nobody everybody x) := by
  cases g
  · have ne : (nobody : Mask ι) = everybody := funext fun j => False.elim (by simpa using c j)
    change enroll x = _
    rw [ne,InPlace.swap]
    grind
  rename_i i t
  rw [Library.allBits]
  split
  · exact a.single i ‹_› x
  exact a.full _ ⟨fun h => Bool.false_ne_true (by simpa [solo,nobody] using (congrFun h i).symm),‹_›⟩ x

theorem Correct.star (a : Correct l g emit) (c : Covers g) :
    run emit g (enroll x) (l.star g y) = enroll (InPlace.swap nobody y x) := by
  rw [Library.star]
  split
  · subst y
    change enroll x = _
    unfold InPlace.swap
    grind
  split
  · subst y
    exact a.all_spec c
  exact a.proper _ ⟨‹_›,‹_›⟩ x

theorem Correct.center (a : Correct l g emit) (c : Covers g) :
    run emit g (enroll x) (l.center g y m) = enroll (InPlace.edit x ⟨nobody,y,m⟩) := by
  cases m
  · exact a.star c
  change run _ _ _ (l.write y) = _
  rw [Library.write]
  split
  · subst y
    change enroll x = _
    simp [InPlace.edit]
    grind
  split
  · subst y
    exact a.fill x
  exact a.put _ ⟨‹_›,‹_›⟩ x

theorem Correct.execute (a : Correct l g emit) (c : Covers g) (e : InPlace.Edit (Mask ι)) :
    run emit g (enroll x) (l.code g e) = enroll (InPlace.edit x e) := by
  rw [Library.code,thenDo,thenDo,a.star c,a.center c,a.star c,Core.conjugate]

theorem Bounded.star (h : Bounded l p) : (l.star g y).length ≤ p := by
  rw [Library.star]
  split
  · exact Nat.zero_le _
  split
  · cases g
    · exact Nat.zero_le _
    rw [Library.allBits]
    split
    · exact h.positive
    exact h.full _
  exact h.proper _

theorem Bounded.center (h : Bounded l p) : (l.center g y m).length ≤ p := by
  rw [Library.center]
  split
  · rw [Library.write]
    split
    · exact Nat.zero_le _
    split
    · exact h.positive
    exact h.put _
  exact h.star

theorem Bounded.edit (h : Bounded l p) (e : InPlace.Edit (Mask ι)) :
    (l.code g e).length ≤ 3*p := by
  have t := h.star (g:=g) (y:=e.a)
  have j := h.center (g:=g) (y:=InPlace.swap nobody e.a e.b) (m:=e.merge)
  rw [Library.code,List.length_append,List.length_append]
  omega

open Colors

variable {n : Nat} {table : SetOf n → SetOf n} {z : SetOf n}
  {book : Library (Fin n) C} {issue : C → Action (Fin n)}

local instance codeEq : DecidableEq (SetOf n) := InPlace.equal

def Library.compile (k : Library (Fin n) C) (f : SetOf n → SetOf n) :=
  (InPlace.edits f).flatMap (k.code (List.finRange n))

theorem Correct.universal (h : Correct book (List.finRange n) issue) :
    Moves (List.finRange n) (enroll z) ((book.compile table).map issue) (enroll (table z)) := by
  rw [Library.compile,List.map_flatMap]
  apply InPlace.program_ok
  intro e v
  exact ordered_move (h.valid _) (h.execute List.mem_finRange e)

theorem Bounded.slots (h : Bounded book p) :
    ((book.compile table).map issue).length ≤ (3*p)*2^n := by
  rw [Library.compile,List.map_flatMap]
  apply InPlace.program_cost
  intro e
  rw [List.length_map]
  exact h.edit e

end Pinwheel.Collective.Flow.Row
