import Pinwheel.Collective.SwitchLoop

/-! Exact passive control cost for every finite transformation. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}
  {ys zs : List Nat}

theorem reduceTask (a : Task K xs g) (ih : Sub K xs g) : Solve K xs g := by
  by_cases cover : Covered xs g
  · cases mx : xs.max?
    · rw [List.max?_eq_none_iff.mp mx]
      exact ⟨[],emptyBudget _,Nat.le_refl _,by simp,fun _ _ _ => unchanged _ _⟩
    · obtain ⟨_,r⟩ := pivot a.toProblem (cover.inside a) (cover.distinct a) mx
      obtain ⟨_,_,c⟩ := cut a r
      exact c.solve a cover ih
  · apply Classical.byContradiction
    intro no
    apply cover
    intro i hi
    exact Classical.byContradiction fun e => no (leaf a ih hi e)

theorem Task.solve (a : Task K xs g) : Solve K xs g := by
  suffices ∀ n, ∀ ys : List Nat, ys.length = n → Task K ys g → Solve K ys g from
    this xs.length xs rfl a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys len d
    exact reduceTask d (fun zs lt => ih zs.length (by omega) zs rfl)

theorem support_mem : i ∈ support xs g ↔ i ∈ xs ∧ g i ≠ i := by
  simp [support]

theorem task (a : Problem K xs g) (pos : ∀ i ∈ xs, 0 < i) :
    Task K (support xs g) g := by
  have sub : (support xs g).Sublist xs := List.filter_sublist
  refine ⟨⟨sub.nodup a.clean,fun i h => a.index i (sub.subset h),
    fun i h => a.target i (sub.subset h)⟩,fun i h => pos i (sub.subset h),?_⟩
  exact fun i h => (support_mem.mp h).2

theorem optimal (a : Problem K xs g) (pos : ∀ i ∈ xs, 0 < i) :
    ∃ p : Script, Passive p ∧ edits K p = (support xs g).length ∧
      p.length ≤ 2*(support xs g).length ∧ (∀ i ∈ xs, Choice K p i (g i)) ∧
      (∀ i, 0 < i → i ∉ xs → Stable K p i) := by
  obtain ⟨p,r⟩ := (task a pos).solve
  have v : ∀ i ∈ xs, Choice K p i (g i) := by
    intro i hi
    by_cases e : g i = i
    · rw [e]
      exact (r.keep i (pos i hi) (by simp [support_mem,e])).fixed
    · exact r.active i (support_mem.mpr ⟨hi,e⟩)
  have bound := lower (g:=g) (p:=p) a.clean a.index (fun i hi => ⟨_,_,v i hi⟩)
  refine ⟨p,r.budget.safe,Nat.le_antisymm r.budget.limit bound,r.length,v,?_⟩
  exact fun i positive out => r.keep i positive (fun h => out (support_mem.mp h).1)

end Pinwheel.Collective.Switch
