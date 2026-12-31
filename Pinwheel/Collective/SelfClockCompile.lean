import Pinwheel.Collective.SelfClockCycle

/-! Any simultaneous table on positive phases with the minimum misses. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}
  {xs ys : List Nat} {f g : Nat → Nat}

def Inside (xs : List Nat) (f : Nat → Nat) :=
  ∀ i ∈ xs, f i ≠ i ∧ f i ∈ xs

def Distinct (xs : List Nat) (f : Nat → Nat) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i < j → f i ≠ f j

theorem onto (p : Problem K xs f) (h : Inside xs f)
    (d : Distinct xs f) (hi : i ∈ xs) : ∃ j ∈ xs, f j = i := by
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ p.clean
    intro a b ha hb ne
    change f a ≠ f b
    change a ≠ b at ne
    by_cases lt : a < b
    · exact d a ha b hb lt
    · exact Ne.symm (d b hb a ha (by omega))
  apply Classical.byContradiction
  intro miss
  have sub : xs.map f ⊆ xs.erase i := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact p.clean.mem_erase_iff.mpr ⟨fun e => miss ⟨j,hj,e⟩,(h j hj).2⟩
  have b := nd.length_le_of_subset sub
  rw [List.length_map, List.length_erase_of_mem hi] at b
  have := List.length_pos_of_mem hi
  omega

theorem pivot (p : Problem K xs f) (h : Inside xs f)
    (d : Distinct xs f) (m : xs.max? = some x) : ∃ y, Pivot xs f x y := by
  obtain ⟨hx,top⟩ := List.max?_eq_some_iff.mp m
  obtain ⟨y,hy,eq⟩ := onto p h d hx
  refine ⟨y,?_,hx,hy,?_,?_,eq⟩
  · intro hz
    obtain ⟨i,hi,e⟩ := onto p h d hz
    have := (p.target i hi).1
    omega
  · exact Nat.lt_of_le_of_ne (top _ (h x hx).2) (h x hx).1
  · exact Nat.lt_of_le_of_ne (top y hy) (fun e => (h y hy).1 (eq.trans e.symm))

theorem reduce (p : Problem K xs f) (ih : Smaller K xs) : Goal K xs f := by
  apply Classical.byContradiction
  intro no
  have h : Inside xs f := by
    intro i hi
    exact ⟨fun e => no (leaf p ih hi (.inl e)),
      Classical.byContradiction (fun a => no (leaf p ih hi (.inr a)))⟩
  have d : Distinct xs f := by
    intro i hi j hj lt eq
    exact no (duplicate p ih hi hj lt eq)
  apply no
  cases m : xs.max?
  · rw [List.max?_eq_none_iff.mp m]
    exact ⟨[],by simp [scratch],by simp,fun _ _ _ _ => rfl⟩
  · obtain ⟨_,r⟩ := pivot p h d m
    exact r.close p ih

theorem Problem.compile (p : Problem K xs f) : ∃ w, Solves K xs f w := by
  suffices ∀ n, ∀ ys : List Nat, ys.length = n → ∀ g, Problem K ys g → Goal K ys g from
    this xs.length xs rfl f p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys len g a
    apply reduce a
    exact fun zs lt => ih zs.length (by omega) zs rfl

end Pinwheel.Collective.SelfClock
