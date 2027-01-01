import Pinwheel.Collective.StarsCapacity

/-! Counting from disjoint fibers. Each ticket has a unique owner whenever
the fiber is nonempty. The order of a list is immaterial. -/
namespace Pinwheel.Collective.Subscription

variable {α β : Type} {xs : List α} {f : α → β} {g : α → List β} {k : Nat}

theorem map_unique (h : xs.Nodup) (e : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs
  · exact List.nodup_nil
  rename_i a xs ih
  obtain ⟨z,d⟩ := List.nodup_cons.mp h
  rw [List.map_cons,List.nodup_cons]
  refine ⟨?_,ih d (fun b m c u => e b (List.mem_cons_of_mem _ m) c (List.mem_cons_of_mem _ u))⟩
  intro p
  obtain ⟨b,w,q⟩ := List.mem_map.mp p
  exact z ((e _ (List.mem_cons_of_mem _ w) _ List.mem_cons_self q) ▸ w)

theorem flat_unique (h : xs.Nodup)
    (e : ∀ a ∈ xs, (g a).Nodup)
    (d : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y ∈ g a, y ∈ g b → a = b) :
    (xs.flatMap g).Nodup := by
  induction xs
  · exact List.nodup_nil
  rename_i a xs ih
  obtain ⟨z,t⟩ := List.nodup_cons.mp h
  rw [List.flatMap_cons,List.nodup_append]
  refine ⟨e a List.mem_cons_self, ih t
      (fun b m => e b (List.mem_cons_of_mem _ m))
      (fun b m c u => d b (List.mem_cons_of_mem _ m) c (List.mem_cons_of_mem _ u)),?_⟩
  rintro y p _ q rfl
  obtain ⟨b,m,u⟩ := List.mem_flatMap.mp q
  have := d a List.mem_cons_self b (List.mem_cons_of_mem _ m) _ p u
  exact z (this ▸ m)

theorem flat_size (h : ∀ a ∈ xs, (g a).length = k) :
    (xs.flatMap g).length = k * xs.length := by
  rw [List.length_flatMap,List.map_congr_left h,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

end Pinwheel.Collective.Subscription
