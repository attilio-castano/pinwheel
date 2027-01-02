import Pinwheel.Collective.SelfClockFrame

/-! A word preserving distinct live labels can miss for at most one of them per internal boundary. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}

def exits (K : Nat) (w : List Frame) (qs : List (Option Nat)) :=
  qs.map fun z => (SelfClock.run K z w).1

def levy (K : Nat) (w : List Frame) (qs : List (Option Nat)) :=
  (qs.map fun z => (SelfClock.run K z w).2).sum

theorem distinct_in {α β : Type} {zs : List α} {op : α → β}
    (h : (zs.map op).Nodup) : zs.Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h
  exact h.imp (fun hx eq => hx (congrArg op eq))

theorem only_one (h : qs.Nodup) : qs.count none ≤ 1 := by
  induction qs
  · simp
  rename_i q qs ih
  rw [List.nodup_cons] at h
  cases q
  · simp [List.count_eq_zero_of_not_mem h.1]
  · simpa using ih h.2

theorem exits_step (K : Nat) (c : Frame) (w : List Frame) (qs : List (Option Nat)) :
    exits K (c :: w) qs = exits K w (qs.map (step K c)) := by
  simp [exits,List.map_map,Function.comp_def,SelfClock.run]

theorem levy_step (K : Nat) (c : Frame) (w : List Frame) (qs : List (Option Nat)) :
    levy K (c :: w) qs = (qs.map (step K c)).count none + levy K w (qs.map (step K c)) := by
  induction qs
  · simp [levy]
  rename_i z qs ih
  unfold levy at ih ⊢
  cases eq : step K c z <;> simp only [List.map_cons,List.sum_cons,SelfClock.run,eq,List.count_cons]
  · simp [SelfClock.run,skip] at *; omega
  · simp [SelfClock.run,skip] at *; omega

theorem capacity (inj : (exits K w qs).Nodup) (live : none ∉ exits K w qs) :
    levy K w qs ≤ w.length-1 := by
  induction w generalizing qs
  · simp [levy,SelfClock.run,List.map_const',List.sum_replicate_nat]
  rename_i c w ih
  rw [exits_step] at inj live
  have old := ih inj live
  have one := only_one (distinct_in inj)
  rw [levy_step,List.length_cons]
  by_cases h : w = []
  · subst w
    simp [exits,SelfClock.run] at live
    have z : (qs.map (step K c)).count none = 0 := List.count_eq_zero_of_not_mem (by simpa using live)
    omega
  · have : 0 < w.length := List.length_pos_iff.mpr h
    omega

theorem bill (exec : ∀ i ∈ xs, Maps K w i (g i) (δ i))
    (ok : (xs.map g).Nodup) : (xs.map δ).sum ≤ w.length-1 := by
  have out : exits K w (xs.map some) = (xs.map g).map some := by
    simp only [exits,List.map_map,Function.comp_def]
    exact List.map_congr_left fun i hi => congrArg Prod.fst (exec i hi)
  have cost : levy K w (xs.map some) = (xs.map δ).sum := by
    simp only [levy,List.map_map,Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun i hi => congrArg Prod.snd (exec i hi))
  rw [← cost]
  apply capacity
  · rw [out]
    unfold List.Nodup at *
    simpa [List.pairwise_map] using ok
  · simp [out]

end Pinwheel.Collective.Switch
