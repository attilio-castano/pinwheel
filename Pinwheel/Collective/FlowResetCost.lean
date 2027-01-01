import Pinwheel.Collective.FlowNecessity

/-! A constant mixed output costs exactly five commands. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

def reset (y : Mask ι) : List (Cmd ι) := [.retire,.wake] ++ send y

variable {w : List (Cmd ι)}

theorem reveal (c : Covers g) {w : List (Cmd ι)} (h : run g (enroll x) w = enroll y) :
    (w.foldl (next g) (x,nobody)).1 = y := by
  have h' := congrArg view h
  rw [model c,encoded,encoded] at h'
  exact congrArg Prod.fst h'

theorem reset_ok (c : Covers g) (u : y ≠ everybody) : run g (enroll x) (reset y) = enroll y := by
  have z : run g (enroll x) [.retire,.wake] = enroll everybody := by
    rw [←restore (s:=run _ _ _),model c,encoded]
    simp [next,yes,offer,nobody,enroll]
  rw [reset,thenDo,z,sends,Core.full_target c u]

theorem cannot_fix (c : Covers g) (m : Mixed y)
    (h : run g (enroll y) [.wake,.protect a,.retire,.question d] = enroll y) : False := by
  have e := reveal c h
  have u : yes g y nobody everybody = true := by
    cases b : yes g y nobody everybody
    · exact False.elim (m.1 ((Core.clear_iff c).mp b))
    rfl
  simp only [List.foldl_cons,List.foldl_nil,next,u,if_true] at e
  cases b : yes g y nobody a
  · rw [b,if_neg (by decide)] at e
    exact m.1 e.symm
  obtain ⟨i,_,l,_,k⟩ := yes_iff.mp b
  have q := congrFun e i
  simp [b,l,k,nobody] at q

theorem min_reset (c : Covers g) (m : Mixed y) (h : ∀ v, run g (enroll v) w = enroll y) :
    5 ≤ w.length := by
  obtain ⟨a,d,t⟩ := forced c m (h nobody)
  have e := t.length_le
  apply Classical.byContradiction
  intro p
  have eq : [Cmd.wake,.protect a,.retire,.question d] = w :=
    t.eq_of_length (by simp; simp at e; omega)
  exact cannot_fix c m (a:=a) (d:=d) (eq.symm ▸ h y)

theorem exact_reset (c : Covers g) (m : Mixed y) :
    ((reset y).length = 5 ∧ ∀ v, run g (enroll v) (reset y) = enroll y) ∧
      ∀ w, (∀ v, run g (enroll v) w = enroll y) → 5 ≤ w.length := by
  exact ⟨⟨rfl,fun _ => reset_ok c m.2⟩,fun _ => min_reset c m⟩

end Pinwheel.Collective.Flow.Four
