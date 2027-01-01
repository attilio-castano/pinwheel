import Pinwheel.Collective.FlowHubShift
import Pinwheel.Collective.FlowRowCount

/-! Choose the permutation or vacancy invariant before touching the
roster. All decisions here are compile time, including the final relabel. -/
namespace Pinwheel.Collective.Flow.Hub

open InPlace

variable {α : Type} [DecidableEq α] {z a b x : α} {l : List α}
  {f : α → α} {vacant : Bool} {fuel : Nat}

def hole (l : List α) (f : α → α) := l.find? fun y => !(l.any fun i => f i == y)

def plan (z : α) (l : List α) (f : α → α) : List (Step α) :=
  let t := l.erase z
  let cap := 2*t.length+1
  match hole l f with
  | none => trace z false cap f t
  | some y => trace z true cap (swap z y ∘ f) t ++ [⟨y,false⟩]

omit [DecidableEq α] in
theorem one_to_one (n : (l.map f).Nodup) (u : a ∈ l) (v : b ∈ l) (w : f a = f b) : a = b := by
  induction l
  · contradiction
  rename_i i t ih
  obtain ⟨p,q⟩ := List.nodup_cons.mp n
  rcases List.mem_cons.mp u with e|e <;> rcases List.mem_cons.mp v with h|h
  · exact e.trans h.symm
  · subst i; exact False.elim (p (List.mem_map.mpr ⟨_,h,w.symm⟩))
  · subst i; exact False.elim (p (List.mem_map.mpr ⟨_,e,w⟩))
  exact ih q e h

theorem permutes (n : l.Nodup) (c : ∀ x, x ∈ l) (h : hole l f = none) : Function.Injective f := by
  have p : (l.map f).Perm l := by
    apply Cancel.permuteList n
    · intro i r
      have d := List.find?_eq_none.mp h _ r
      simpa [List.any_eq_true] using d
    simp
  exact fun _ _ e => one_to_one (p.symm.nodup n) (c _) (c _) e

theorem avoids (c : ∀ x, x ∈ l) (h : hole l f = some a) : (swap z a ∘ f) x ≠ z := by
  have r := List.find?_some h
  have k : f x ≠ a := by
    simp at r
    exact r _ (c _)
  simp [swap,k]
  grind

theorem initial_state (n : l.Nodup) (c : ∀ x, x ∈ l)
    (inj : vacant = false → Function.Injective f) : Good z vacant f (l.erase z) := by
  refine ⟨n.not_mem_erase,inj,?_⟩
  intro i k e
  exact False.elim (e ((List.mem_erase_of_ne k).mpr (c _)))

theorem exact_plan (n : l.Nodup) (c : ∀ x, x ∈ l) :
    (plan z l f).foldl (act z) x = f x := by
  unfold plan
  cases e : hole l f
  · exact enough (initial_state n c (fun _ => permutes n c e)) (by simp [supply]; grind) (by simp)
  rename_i a
  dsimp only
  rw [List.foldl_append, enough (initial_state n c (by simp)) (by simp [supply]; grind) (fun _ => avoids c e)]
  exact inverse z a (f x)

theorem steps (c : z ∈ l) : (plan z l f).length ≤ 2*l.length := by
  have j := List.length_pos_of_mem c
  have t := List.length_erase_of_mem c
  unfold plan
  cases e : hole l f <;> dsimp only
  · exact Nat.le_trans bound (by omega)
  rw [List.length_append,List.length_singleton]
  exact Nat.le_trans (Nat.succ_le_succ bound) (by omega)

end Pinwheel.Collective.Flow.Hub
