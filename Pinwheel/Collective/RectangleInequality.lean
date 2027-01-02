import Pinwheel.Collective.RectangleCover
import Pinwheel.Collective.Conversation

/-! One OR group for inequality is exactly an antichain test. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}

def Differs (n : Nat) (l : List Box) :=
  ∀ x y, x.length = n → y.length = n → active l x y = decide (x ≠ y)

theorem included (p : Layers.sub (signature l x) (signature l y))
    (h : active l x z = true) : active l y z = true := by
  induction l
  · simp [active] at h
  rename_i r l ih
  obtain ⟨b,t⟩ := show (r.a x = true → r.a y = true) ∧
    Layers.sub (signature l x) (signature l y) from p
  change (r.holds x z || active l x z) = true at h
  change (r.holds y z || active l y z) = true
  simp only [Box.holds,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  exact h.imp (fun q => ⟨b q.1,q.2⟩) (ih t)

theorem unrelated (e : Differs n l) (a : x.length = n) (b : y.length = n)
    (p : Layers.sub (signature l x) (signature l y)) : x = y := by
  apply Classical.byContradiction
  intro u
  have h : active l x y = true := by rw [e _ _ a b,decide_eq_true u]
  have v := included p h
  simp [e _ _ b b] at v

theorem together (e : Differs n l) : 2^n ≤ (Layers.layer l.length).length := by
  have d : (pattern l n).Nodup := by
    apply uniquePatterns
    intro x y a b p
    exact unrelated e a b (p ▸ Layers.refl _)
  have s : ∀ x ∈ pattern l n, x.length = l.length := by
    intro x a
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp a
    simp [signature]
  have h : Layers.Antichain (pattern l n) := by
    intro x a y b p
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp b
    exact congrArg _ (unrelated e (member.mp m) (member.mp t) p)
  simpa only [pattern,List.length_map,card] using Layers.sperner s d h

theorem less (a : x.length = m) (b : y.length = m)
    (h : ∀ i < m, x[i]?.getD false = true → y[i]?.getD false = true) :
    Layers.sub x y := by
  induction m generalizing x y
  · simp_all [Layers.sub]
  rename_i m ih
  cases x
  · simp at a
  cases y
  · simp at b
  rename_i i x j y
  rw [Layers.sub]
  refine ⟨by simpa using h 0 (by omega),ih (Nat.succ.inj a) (Nat.succ.inj b) ?_⟩
  intro k e
  simpa using h (k+1) (by omega)

end Pinwheel.Collective.Rectangle
