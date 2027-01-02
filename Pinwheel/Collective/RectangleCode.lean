import Pinwheel.Collective.RectangleInequality

/-! Assign each label a middle layer word. One speaker per position tests a directed difference. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}

open Layers (layer)

def code (n m : Nat) (x : Label) := (layer m)[(cube n).idxOf x]?.getD []

def diffBox (n m i : Nat) : Box :=
  ⟨fun x => (code n m x)[i]?.getD false,fun y => !(code n m y)[i]?.getD false⟩

def compareLabels (n m : Nat) := (List.range m).map (diffBox n m)

theorem fits (e : 2^n ≤ (layer m).length) (a : x.length = n) :
    (cube n).idxOf x < (layer m).length := by
  have h := List.idxOf_lt_length_of_mem (member.mpr a)
  rw [card] at h
  omega

theorem sits (e : 2^n ≤ (layer m).length) (a : x.length = n) :
    code n m x ∈ layer m := by
  rw [code,List.getElem?_eq_getElem (fits e a)]
  exact List.getElem_mem _

theorem width (e : 2^n ≤ (layer m).length) (a : x.length = n) : (code n m x).length = m := by
  exact member.mp (List.mem_filter.mp (sits e a)).1

theorem decodes (e : 2^n ≤ (layer m).length) (a : x.length = n)
    (b : y.length = n) (p : code n m x = code n m y) : x = y := by
  have z := congrArg ((layer m).idxOf ·) p
  simp only [code,List.getElem?_eq_getElem (fits e a),List.getElem?_eq_getElem (fits e b),
    Option.getD_some,(Layers.layer_unique m).idxOf_getElem] at z
  have w := congrArg (fun i : Nat => (cube n)[i]?) z
  simp only [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (member.mpr a)),
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (member.mpr b)),
    List.getElem_idxOf,Option.some.injEq] at w
  exact w

theorem implements (e : 2^n ≤ (layer m).length) : Differs n (compareLabels n m) := by
  intro x y a b
  apply Bool.eq_iff_iff.mpr
  simp only [active,compareLabels,List.any_eq_true,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨i,_,rfl⟩,p⟩ rfl
    simp [diffBox,Box.holds] at p
  · intro h
    apply Classical.byContradiction
    intro v
    apply h
    apply decodes e a b
    apply Layers.same m _ (sits e a) _ (sits e b)
    apply less (width e a) (width e b)
    intro i l t
    apply Classical.byContradiction
    intro w
    have u := Bool.eq_false_iff.mpr w
    exact v ⟨_,⟨i,l,rfl⟩,by simp [diffBox,Box.holds,t,u]⟩

theorem iffSize : (∃ l, l.length = m ∧ Differs n l) ↔ 2^n ≤ (layer m).length := by
  constructor
  · rintro ⟨l,rfl,e⟩
    exact together e
  · exact fun e => ⟨compareLabels n m,by simp [compareLabels],implements e⟩

end Pinwheel.Collective.Rectangle
