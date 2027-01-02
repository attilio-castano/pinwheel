import Pinwheel.Collective.FlowScreen

/-! Certify a successful run by naming some of the people who took part.
Any smaller roster containing the names still ends clear. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x l r : Mask ι}
  {t : Test ι} {w : List (Test ι)} {names : List ι}

def Same (x l r : Mask ι) := ∀ i, x i = true → r i = l i

def Clear (x l : Mask ι) := ∀ i, x i = true → l i = false

structure Certificate (g : List ι) (l : Mask ι) (w : List (Test ι)) (names : List ι) : Prop where
  adequate : ∀ x r, (∀ i ∈ names, x i = true) → Same x l r → Clear x (walk g x r w)
  budget : names.length+1 ≤ w.length
  held : ∀ i ∈ names, l i = true → names.length+2 ≤ w.length
  total : names ≠ [] → Covers names → names.length+2 ≤ w.length

def FreeRun (g : List ι) (l : Mask ι) (w : List (Test ι)) :=
  Clear everybody l ∧ ∀ x r, Clear x r → Clear x (walk g x r w)

theorem Same.clear (e : Same x l r) (h : Clear everybody l) : Clear x r := by
  intro j a
  rw [e j a,h j rfl]

theorem Same.edit (e : Same x l r)
    (h : yes g x r t.fromSet = yes g everybody l t.fromSet) :
    Same x (act g everybody l t) (act g x r t) := by
  intro j a
  simp only [act,h,Screen.edit]
  by_cases z : yes g everybody l t.fromSet = true <;>
    by_cases b : t.renew = true <;> simp [z,b,e j a]

theorem Same.no (e : Same x l r) (h : yes g everybody l t.fromSet = false) :
    Same x (act g everybody l t) (act g x r t) := by
  apply e.edit
  rw [h]
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨j,m,y,b,c⟩ := yes_iff.mp a
  have : yes g everybody l t.fromSet = true := yes_iff.mpr ⟨j,m,rfl,(e j y).symm.trans b,c⟩
  simp [h] at this

def Witness (g : List ι) (l : Mask ι) (t : Test ι) (i : ι) :=
  i ∈ g ∧ l i = false ∧ t.fromSet i = true

theorem Witness.heard (h : Witness g l t i) : yes g everybody l t.fromSet = true := by
  exact yes_iff.mpr ⟨i,h.1,rfl,h.2⟩

theorem Same.via (e : Same x l r) (h : Witness g l t i) (v : x i = true) :
    Same x (act g everybody l t) (act g x r t) := by
  apply e.edit
  rw [h.heard]
  exact yes_iff.mpr ⟨i,h.1,v,(e i v).trans h.2.1,h.2.2⟩

theorem persists (h : yes g everybody l t.fromSet = true) (p : l i = true) :
    act g everybody l t i = true := by
  simp [act,edit,h,p]

theorem Same.small (e : Same x l r) (h : Witness g l t i)
    (f : ∀ j, j ≠ i → act g everybody l t j = false) :
    Same x (act g everybody l t) (act g x r t) := by
  by_cases v : x i = true
  · exact e.via h v
  by_cases b : yes g x r t.fromSet = true
  · exact e.edit (b.trans h.heard.symm)
  intro j q
  have m := f j (by grind)
  have u : l j = false := Bool.eq_false_iff.mpr (fun a => by
    have := persists h.heard a
    simp [m] at this)
  rw [m]
  by_cases y : t.renew = true <;> simp [act,Screen.edit,b,y,nobody,e j q,u]

theorem FreeRun.positive (e : FreeRun g (act g everybody l t) w)
    (h : yes g everybody l t.fromSet = true) : FreeRun g l (t::w) := by
  have f (j : ι) := e.1 j rfl
  simp only [act,edit,h,if_true,Bool.or_eq_false_iff] at f
  refine ⟨fun j _ => (f j).1,?_⟩
  intro y s c
  rw [walk_cons]
  apply e.2
  intro j q
  by_cases a : yes g y s t.fromSet = true <;> by_cases b : t.renew = true <;>
    simp [act,edit,a,b,nobody,c j q,(f j).2]

end Pinwheel.Collective.Flow.Screen
