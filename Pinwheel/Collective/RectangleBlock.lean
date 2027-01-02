import Pinwheel.Collective.RectangleSeven

/-! One OR group per block of coordinates. Omit the zero row. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {offset d : Nat} {ds : List Nat}

def chunk (offset d : Nat) (x : Label) := (x.drop offset).take d

def memberBox (offset d : Nat) (u : Label) : Box :=
  ⟨fun x => chunk offset d x == u,fun y => dot u (chunk offset d y)⟩

def group (offset d : Nat) :=
  ((cube d).erase (List.replicate d false)).map (memberBox offset d)

def schedule (offset : Nat) : List Nat → List (List Box)
  | [] => []
  | d::ds => group offset d :: schedule (offset+d) ds

def bill (ds : List Nat) := (ds.map fun d => 2^d-1).sum

theorem dotZero : dot (List.replicate d false) y = false := by
  induction d generalizing y
  · rfl
  rename_i d ih
  cases y <;> simp [List.replicate_succ,dot,ih]

theorem nonempty : List.replicate d false ∈ cube d := by
  exact member.mpr (List.length_replicate ..)

theorem groupSize : (group offset d).length = 2^d-1 := by
  rw [group,List.length_map,List.length_erase_of_mem nonempty,card]

theorem groupActive (h : offset+d ≤ x.length) :
    active (group offset d) x y = dot (chunk offset d x) (chunk offset d y) := by
  apply Bool.eq_iff_iff.mpr
  rw [active,List.any_eq_true]
  constructor
  · rintro ⟨r,t,w⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp t
    simp only [Box.holds,memberBox,Bool.and_eq_true,beq_iff_eq] at w
    rw [w.1]
    exact w.2
  · intro w
    have b : chunk offset d x ≠ List.replicate d false := fun e =>
      Bool.noConfusion (show false = true by rw [e,dotZero] at w; exact w)
    have v : chunk offset d x ∈ cube d := by
      rw [member,chunk,List.length_take,List.length_drop]
      omega
    refine ⟨_,List.mem_map.mpr ⟨_,(List.mem_erase_of_ne b).mpr v,rfl⟩,?_⟩
    simp [Box.holds,memberBox,w]

theorem dotStep : dot x y = (dot (x.take d) (y.take d) ^^ dot (x.drop d) (y.drop d)) := by
  induction d generalizing x y
  · simp [dot]
  rename_i d ih
  cases x
  · simp [dot]
  cases y
  · simp [dot]
  rename_i b x a y
  rw [List.take_succ_cons,List.take_succ_cons,List.drop_succ_cons,List.drop_succ_cons,dot,dot,
    ih (x:=x) (y:=y),Bool.xor_assoc]

theorem executes (h : offset+ds.sum = x.length) :
    read (schedule offset ds) x y = dot (x.drop offset) (y.drop offset) := by
  induction ds generalizing offset
  · simp only [List.sum_nil,Nat.add_zero] at h
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq h.symm)]
    rfl
  rename_i d ds ih
  rw [List.sum_cons,←Nat.add_assoc] at h
  rw [schedule,read,groupActive (by omega),ih h,chunk,chunk,←List.drop_drop,←List.drop_drop]
  exact dotStep.symm

theorem correct : Correct ds.sum (schedule 0 ds) := by
  intro x y h _
  rw [executes (by omega),List.drop_zero,List.drop_zero]

theorem costs : (schedule offset ds).length = ds.length ∧
    offers (schedule offset ds) = bill ds := by
  induction ds generalizing offset
  · exact ⟨rfl,rfl⟩
  rename_i d ds ih
  have v : ∀ l ls, offers (l::ls) = l.length+offers ls := fun l ls => by simp [offers]
  rw [schedule,List.length_cons,List.length_cons,(ih (offset:=offset+d)).1,v,groupSize,
    (ih (offset:=offset+d)).2]
  simp [bill]

end Pinwheel.Collective.Rectangle
