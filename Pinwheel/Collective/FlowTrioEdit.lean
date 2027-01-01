import Pinwheel.Collective.FlowTrioStart

/-! Use a single bit as divider only when exchanging empty and full.
For other destinations use membership of the destination itself. -/
namespace Pinwheel.Collective.Flow.Trio

open Screen Cmd

variable {ι : Type} {g : List ι} {x y d : Mask ι} {w : List (Cmd ι)}
  [DecidableEq ι] [DecidableEq (Mask ι)]

def allBits : List ι → List (Cmd ι)
  | [] => []
  | i::_ => if solo i = everybody then [A everybody] else full.map (rename (solo i))

def star (g : List ι) (y : Mask ι) :=
  if y = nobody then [] else if y = everybody then allBits g else proper.map (rename y)

def write (y : Mask ι) : List (Cmd ι) :=
  if y = nobody then [] else if y = everybody then [A nobody] else put.map (rename y)

def center (g : List ι) (y : Mask ι) (m : Bool) :=
  if m then write y else star g y

def code (g : List ι) (e : InPlace.Edit (Mask ι)) :=
  star g e.a ++ center g (InPlace.swap nobody e.a e.b) e.merge ++ star g e.a

theorem all_spec (c : Covers g) : run g (enroll x) (allBits g) =
    enroll (InPlace.swap nobody everybody x) := by
  cases g
  · have ne : (nobody : Mask ι) = everybody := funext fun j => False.elim (by simpa using c j)
    change enroll x = _
    rw [ne,InPlace.swap]
    grind
  rename_i i l
  rw [allBits]
  split
  · exact one c ‹_›
  exact change_full c ⟨fun h => Bool.false_ne_true (by simpa [solo,nobody] using (congrFun h i).symm),‹_›⟩

theorem star_spec (c : Covers g) : run g (enroll x) (star g y) =
    enroll (InPlace.swap nobody y x) := by
  rw [star]
  split
  · subst y
    change enroll x = _
    unfold InPlace.swap
    grind
  split
  · subst y
    exact all_spec c
  exact exchange c ⟨‹_›,‹_›⟩

omit [DecidableEq ι] in
theorem write_spec (c : Covers g) : run g (enroll x) (write y) =
    enroll (InPlace.edit x (first y true)) := by
  rw [write]
  split
  · subst y
    change enroll x = _
    simp [first,InPlace.edit]
    grind
  split
  · subst y
    exact merge_full c
  exact collapse c ⟨‹_›,‹_›⟩

theorem center_spec {m : Bool} (c : Covers g) : run g (enroll x) (center g y m) =
    enroll (InPlace.edit x (first y m)) := by
  cases m
  · exact star_spec c
  exact write_spec c

theorem execute (c : Covers g) (e : InPlace.Edit (Mask ι)) :
    run g (enroll x) (code g e) = enroll (InPlace.edit x e) := by
  rw [code,join,join,star_spec c,center_spec c,star_spec c,first,Core.conjugate]

theorem star_cost : (star g y).length ≤ 17 := by
  unfold star allBits
  cases g <;> repeat' split
  all_goals simp [proper,full,stem]

theorem center_cost {m : Bool} : (center g y m).length ≤ 17 := by
  cases m
  · exact star_cost
  change (write y).length ≤ 17
  rw [write]
  repeat' split
  all_goals simp [put,stem]

theorem edit_cost (e : InPlace.Edit (Mask ι)) : (tape (code g e)).length ≤ 51 := by
  have a := star_cost (g:=g) (y:=e.a)
  have b := center_cost (g:=g) (y:=InPlace.swap nobody e.a e.b) (m:=e.merge)
  rw [cost,code,List.length_append,List.length_append]
  omega

end Pinwheel.Collective.Flow.Trio
