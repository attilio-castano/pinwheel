import Pinwheel.Collective.SwitchSpare

/-! Every saturated computation with distinct positive answers can spare position zero. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}

theorem tight (inj : (exits K w qs).Nodup) (live : none ∉ exits K w qs)
    (nz : some 0 ∉ exits K w qs) (busy : w.length-1 ≤ levy K w qs) :
    (none ∈ qs → some 0 ∉ qs) ∧
    (some 0 ∉ qs → exits K (w.map protect) qs = exits K w qs) := by
  induction w generalizing qs
  · exact ⟨fun _ => by simpa [exits,SelfClock.run] using nz, fun _ => rfl⟩
  rename_i c w ih
  rw [exits_step] at inj live nz
  rw [List.length_cons,levy_step] at busy
  have one := only_one (distinct_in inj)
  have lower := capacity inj live
  have h := ih inj live nz (by omega)
  have free : some 0 ∉ qs.map (step K c) := by
    by_cases z : w = []
    · subst w
      simpa [exits,SelfClock.run] using nz
    · apply h.1
      have : 0 < w.length := List.length_pos_iff.mpr z
      apply Classical.byContradiction
      intro missing
      have zero := List.count_eq_zero_of_not_mem missing
      omega
  constructor
  · exact fun off => hold_zero off (distinct_in inj) free
  · intro fresh
    rw [List.map_cons,exits_step,map_protect fresh,exits_step]
    exact h.2 free

theorem pinned (h : (exits K w ((List.range' 0 K).map some)).Nodup)
    (hi : i < K) (eq : (SelfClock.run K (some i) w).1 = some j) : j = i := by
  have live : Separated K (after K w some) := by
    intro x hx y hy same
    exact Option.some.inj (distinct_out h (x:=some x) (y:=some y)
      (by simp [hx]) (by simp [hy]) same)
  have p : Named K some := fun _ _ => .inr rfl
  have e := (p.run live) i hi
  unfold after at e
  simp [eq] at e
  exact e

theorem tight_fix (qs : List (Option Nat)) (start : qs = (List.range' 1 n).map some)
    (inj : (exits (n+1) w qs).Nodup) (live : none ∉ exits (n+1) w qs)
    (nz : some 0 ∉ exits (n+1) w qs) (busy : w.length-1 ≤ levy (n+1) w qs)
    (hi : some i ∈ qs) (ans : (SelfClock.run (n+1) (some i) w).1 = some j) : j = i := by
  have eq := (tight inj live nz busy).2 (by simp [start])
  have entry := List.map_inj_left.mp eq _ hi
  have full : (exits (n+1) (w.map protect) ((List.range' 0 (n+1)).map some)).Nodup := by
    rw [List.range'_succ,List.map_cons]
    change ((SelfClock.run (n+1) (some 0) (w.map protect)).1 ::
      exits (n+1) (w.map protect) ((List.range' 1 n).map some)).Nodup
    rw [protect_ghost,← start,eq,List.nodup_cons]
    exact ⟨nz,inj⟩
  apply pinned full _ (entry.trans ans)
  simp [start] at hi
  omega

theorem slack (domain : xs = List.range' 1 n)
    (act : ∀ i ∈ xs, Maps (n+1) w i (g i) (δ i))
    (pos : ∀ i ∈ xs, 0 < g i) (inj : (xs.map g).Nodup)
    (hi : i ∈ xs) (move : g i ≠ i) : (xs.map δ).sum + 2 ≤ w.length := by
  have out : exits (n+1) w (xs.map some) = (xs.map g).map some := by
    simp only [exits,List.map_map,Function.comp_def]
    exact List.map_congr_left fun k hk => congrArg Prod.fst (act k hk)
  have cost : levy (n+1) w (xs.map some) = (xs.map δ).sum := by
    simp only [levy,List.map_map,Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun k hk => congrArg Prod.snd (act k hk))
  apply Classical.byContradiction
  intro small
  apply move
  apply tight_fix (xs.map some) (n:=n) (w:=w) (by rw [domain])
  · rw [out]
    unfold List.Nodup at *
    simpa [List.pairwise_map] using inj
  · simp [out]
  · simp [out]
    exact fun j hj => Nat.ne_of_gt (pos j hj)
  · omega
  · simp [hi]
  · exact congrArg Prod.fst (act i hi)

end Pinwheel.Collective.Switch
