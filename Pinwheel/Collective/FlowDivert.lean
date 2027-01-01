import Pinwheel.Collective.FlowPermission

/-! Outsiders save the listeners from an all-hands retirement. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

def cover (y : Mask ι) : Test ι := ⟨opposite y,y,true,nobody⟩

def divert (y : Mask ι) := [testOp (cover y)] ++ close everybody

theorem divert_from (c : Covers g) : run g (showAt x a) (divert y) =
    enroll (fun i => x i && act g x a (cover y) i) := by
  rw [divert,thenDo,one,same,acted,retire c]
  simp [everybody]

theorem save (c : Covers g) : run g (blocked x) (divert y) = enroll x := by
  rw [blocked,divert_from c]
  cases e : yes g x everybody (opposite y) <;> simp [act,cover,edit,e,everybody]

theorem empty_target (c : Covers g) : run g (enroll y) (divert y) = enroll nobody := by
  have h : seen g y (opposite y) = false := by simp [←Bool.not_eq_true,seen_iff,opposite]
  rw [enroll,divert_from c]
  unfold seen at h
  simp only [act,cover,h]
  simp [edit,nobody]; rfl

theorem full_target (c : Covers g) (h : y ≠ everybody) :
    run g (enroll everybody) (divert y) = enroll y := by
  have e : seen g everybody (opposite y) = true := by
    simpa [seen_iff,opposite,c _,everybody,funext_iff] using h
  rw [enroll,divert_from c]
  unfold seen at e
  simp only [act,cover,e]
  simp [edit,nobody,everybody]

end Pinwheel.Collective.Flow.Core
