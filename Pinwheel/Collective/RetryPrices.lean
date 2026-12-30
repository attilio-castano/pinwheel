import Pinwheel.Collective.RetryDebit

/-! List one entry for each match to withhold. Pair the lists
until the shorter one ends, then charge L alone. -/
namespace Pinwheel.Collective.Retry

variable {k : Nat} {x y : Price k} {a : Int} {i : Fin k}
variable {xs ys : List (Fin k)}

def omitAt (xs : List (Fin k)) : Price k := fun i => -(xs.count i : Int)

def losses (a : Int) (x : Price k) :=
  (List.finRange k).flatMap fun i => List.replicate (a-x i).toNat i

theorem omitAt.cons (i : Fin k) (xs : List (Fin k)) :
    omitAt (i::xs) = fun q => debit i q + omitAt xs q := by
  funext q
  simp [omitAt,debit,List.count_cons]
  by_cases e : q = i <;> simp [e,Ne.symm,eq_comm] <;> omega

theorem withholding (hk : 3 ≤ k) (shorter : ys.length ≤ xs.length) :
    Offers id id (omitAt xs) (omitAt ys) := by
  induction xs generalizing ys
  · obtain rfl : ys = [] := by simpa using shorter
    have p := plain hk id id
    exact p.change (fun i => by simp [free,omitAt]) (fun i => by simp [free,omitAt])
  rename_i i xs ih
  cases ys
  · rw [omitAt.cons]
    exact ((alone hk i).seq (ih (ys := []) (by simp))).change (fun _ => rfl)
      (fun q => Int.zero_add _)
  rename_i j ys
  rw [omitAt.cons,omitAt.cons]
  exact (assigned hk i j).seq (ih (by simpa using shorter))

private theorem repeat_count (i : Fin k) (w : List (Fin k)) (m : Fin k → Nat) :
    (w.flatMap fun j => List.replicate (m j) j).count i = w.count i * m i := by
  induction w
  · simp
  rename_i j w ih
  rw [List.flatMap_cons,List.count_append,ih,List.count_cons,List.count_replicate]
  by_cases h : j = i
  · simp [h,Nat.succ_mul,Nat.add_comm]
  simp [h]

theorem lost (a : Int) (x : Price k) (i : Fin k) :
    (losses a x).count i = (a-x i).toNat := by
  rw [losses,repeat_count,List.Nodup.count (List.nodup_finRange k)]
  simp

theorem length_losses (h : ∀ i, x i ≤ a) :
    ((losses a x).length : Int) = k*a-amount x := by
  simp only [losses,List.length_flatMap,List.length_replicate,from_nat]
  simp only [Int.toNat_of_nonneg (Int.sub_nonneg.mpr (h _))]
  rw [← amount,amount_sub,amount_fixed]

private theorem upper (x y : Price k) (xs : List (Fin k)) :
    ∃ a : Int, ∀ i ∈ xs, x i ≤ a ∧ y i ≤ a := by
  induction xs
  · exact ⟨0,by simp⟩
  rename_i j js ih
  obtain ⟨a,h⟩ := ih
  refine ⟨max a (max (x j) (y j)),?_⟩
  intro i m
  rcases List.mem_cons.mp m with rfl | old
  · omega
  have := h i old
  omega

theorem prices_id (hk : 3 ≤ k) (le : amount x ≤ amount y) : Offers id id x y := by
  obtain ⟨a,all⟩ := upper x y (List.finRange k)
  have small (i : Fin k) := all i (List.mem_finRange i)
  have lh := length_losses (fun i => (small i).1)
  have rh := length_losses (fun i => (small i).2)
  have p := withholding (xs := losses a x) (ys := losses a y) hk (by omega)
  apply (p.shift a).change
  · intro i
    have := small i
    simp only [omitAt,lost]
    omega
  intro i
  have := small i
  simp only [omitAt,lost]
  omega

theorem adjust (hk : 3 ≤ k) {f g : Map k} {z t : Price k}
    (w : Offers f g z t) (le : amount x-amount y ≤ amount z-amount t) : Offers f g x y := by
  have a : amount (fun i => x i-z i) ≤ amount (fun i => y i-t i) := by
    rw [amount_sub,amount_sub]
    omega
  apply ((prices_id hk a).seq w).change <;> intro i <;> simp

end Pinwheel.Collective.Retry
