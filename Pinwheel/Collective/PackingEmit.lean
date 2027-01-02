import Pinwheel.Collective.PackingNecessity

/-! Every bin emits a single-frame pulse and each observer starts the next pulse ready. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

def emit (L : Nat) (e : Nat → Nat) (bs : List (List Nat)) : List Bool :=
  bs.flatMap fun s => pulse L (price e s)

theorem charge (d : Nat) (e : Nat → Nat) (s : List Nat) : s.count d * e d ≤ price e s := by
  induction s
  · simp
  rename_i x s ih
  by_cases eq : x=d
  · subst x
    simp only [List.count_cons_self,cons,Nat.succ_mul]
    omega
  rw [List.count_cons,beq_eq_false_iff_ne.mpr eq,cons]
  simp
  omega

theorem Basis.lap (h : Basis D L e) (hd : d ∈ D) : L ≤ d * e d := by
  apply Nat.le_of_dvd (Nat.mul_pos (h.pos d hd) (by have := h.large _ hd; omega))
  apply (h.lcm _).mpr
  intro x hx
  by_cases same : d = x
  · subst x
    exact Nat.dvd_mul_right _ _
  exact Nat.dvd_mul_left_of_dvd (h.other x hx d hd same) _

theorem Basis.bin (h : Basis D L e) (valid : s ⊆ D) (small : price e s < L) (hd : d ∈ D) :
    Closed d (pulse L (price e s)) (s.count d) := by
  obtain ⟨n,eq⟩ := h.congruent valid hd
  have bound : s.count d < d := Nat.lt_of_mul_lt_mul_right (a := e d)
    (Nat.lt_of_le_of_lt (charge d e s) (Nat.lt_of_lt_of_le small (h.lap hd)))
  apply frame bound (by omega)
  have whole := (h.lcm L).mp (Nat.dvd_refl _) d hd
  rw [show L-price e s+s.count d = L-d*n by omega]
  exact Nat.dvd_sub whole (Nat.dvd_mul_right _ _)

theorem Basis.produce (h : Basis D L e) (fit : Fits L e bs) (valid : bs.flatten ⊆ D) :
    (emit L e bs).length = L*bs.length ∧ (emit L e bs).count false = price e bs.flatten ∧
    Closed L (emit L e bs) (price e bs.flatten) ∧
    ∀ d ∈ D, Closed d (emit L e bs) (bs.flatten.count d) := by
  induction bs
  · exact ⟨by simp [emit],rfl,⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  rename_i s bs ih
  rw [List.flatten_cons] at valid
  obtain ⟨hs,ht⟩ := List.append_subset.mp valid
  obtain ⟨len,num,paid,others⟩ := ih (fun u hu => fit u (List.mem_cons_of_mem _ hu)) ht
  have small := fit s (by simp)
  have step : emit L e (s::bs) = pulse L (price e s) ++ emit L e bs := rfl
  rw [step,List.flatten_cons,append]
  refine ⟨?_,?_,(frameAll small).join h.whole paid,?_⟩
  · rw [List.length_append,len,List.length_cons,Nat.mul_succ]
    simp [pulse,on,off]
    omega
  · rw [List.count_append,num]
    simp [pulse,on,off,List.count_replicate]
  intro d hd
  rw [List.count_append]
  exact (h.bin hs small hd).join (h.pos d hd) (others d hd)

theorem Basis.sufficient (h : Basis D L e) (valid : s ⊆ D)
    (p : bs.flatten.Perm s) (fit : Fits L e bs) :
    (emit L e bs).length = L*bs.length ∧ (emit L e bs).count false = price e s ∧
    loss L (emit L e bs) = price e s ∧ Exact D s (emit L e bs) := by
  obtain ⟨len,num,joint,rest⟩ := h.produce fit (p.subset.trans valid)
  rw [← reorder p]
  refine ⟨len,num,joint.paid,?_⟩
  intro d hd
  rw [(rest d hd).paid,p.count_eq]

end Pinwheel.Collective.Packing
