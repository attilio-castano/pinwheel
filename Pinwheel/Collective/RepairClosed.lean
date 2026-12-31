import Pinwheel.Collective.RepairExistence

/-! Frames with no final wait can be concatenated at their advertised prices. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

structure Closed (k : Nat) (w : List Bool) (a : Nat) : Prop where
  paid : loss k w = a
  ready : act k w 0 = 0

def repeatWord (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => repeatWord w n ++ w

theorem Closed.price (h : Closed k w a) (pos : 0 < k) (u : List Bool) :
    loss k (w++u) = a + loss k u := by
  have := used pos w
  have := used pos u
  rw [loss,Stages.split pos,List.count_append,h.ready,← h.paid]
  unfold loss
  omega

theorem Closed.join (h : Closed k w a) (pos : 0 < k) (g : Closed k u b) :
    Closed k (w++u) (a+b) := by
  refine ⟨by rw [h.price pos,g.paid],?_⟩
  rw [Cycle.append,h.ready,g.ready]

theorem Closed.times (h : Closed k w a) (pos : 0 < k) (n : Nat) :
    Closed k (repeatWord w n) (a*n) := by
  induction n
  · exact ⟨by simp [loss,repeatWord],rfl⟩
  rename_i ih
  rw [Nat.mul_succ]
  exact ih.join pos h

theorem repeatCount (w : List Bool) (n : Nat) :
    (repeatWord w n).count false = w.count false * n := by
  induction n
  · simp [repeatWord]
  rename_i ih
  rw [repeatWord,List.count_append,ih,Nat.mul_succ]

theorem repeatSize (w : List Bool) (n : Nat) :
    (repeatWord w n).length = w.length * n := by
  induction n
  · simp [repeatWord]
  rename_i ih
  rw [repeatWord,List.length_append,ih,Nat.mul_succ]

theorem waitUnique (pos : 0 < k) (valid : i < k) (w : List Bool)
    (eq : k ∣ w.count true + loss k w + i) : act k w 0 = i := by
  have v := Cycle.closed w pos
  have h : k ∣ w.count true + loss k w + act k w 0 := ⟨_,(cycles pos w).symm⟩
  have a := Nat.dvd_sub h eq
  have b := Nat.dvd_sub eq h
  rw [Nat.add_sub_add_left] at a b
  have := Nat.eq_zero_of_dvd_of_lt a (by omega)
  have := Nat.eq_zero_of_dvd_of_lt b (by omega)
  omega

theorem finish (valid : i < k) (openings : i ≤ n) (w : List Bool)
    (eq : k ∣ w.count true + loss k w + i) : Closed k (w++off n) (loss k w + i) := by
  have pos : 0 < k := by omega
  have := waitUnique pos valid w eq
  refine ⟨?_,?_⟩
  · rw [grant pos,this,Nat.min_eq_right openings]
  rw [Cycle.append,Cycle.wait,this]
  omega

theorem noOpen (k n : Nat) : loss k (on n) = 0 := by
  simp [loss,on,List.count_replicate]

theorem suffixGrant (k n : Nat) (pos : 0 < k) : loss k (on n++off i) = min i (act k (on n) 0) := by
  rw [grant pos,noOpen,Nat.zero_add]

def pulse (L e : Nat) := on (L-e) ++ off e

theorem frame (valid : i < k) (openings : i ≤ n) (div : k ∣ L-n+i) :
    Closed k (pulse L n) i := by
  have h := finish valid openings (on (L-n)) (by simpa [noOpen,on,loss,List.count_replicate] using div)
  rwa [noOpen,Nat.zero_add] at h

theorem frameAll (lt : n < L) : Closed L (pulse L n) n := by
  apply frame lt (Nat.le_refl _)
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.dvd_refl _

theorem frameZero (pos : 0 < k) (len : k ∣ L) (part : k ∣ n) : Closed k (pulse L n) 0 := by
  apply frame pos (Nat.zero_le _)
  rw [Nat.add_zero]
  exact Nat.dvd_sub len part

theorem leftover (pos : 0 < k) (period : g ∣ k) (part : g ∣ d) (miss : ¬k ∣ d) (short : r < g) :
    loss k (on d++off r) = r := by
  have h : k ∣ d + act k (on d) 0 := by
    have a : k ∣ (on d).count true + loss k (on d) + act k (on d) 0 := ⟨_,(cycles pos (on d)).symm⟩
    simpa [noOpen,show (on d).count true = d by simp [on]] using a
  have nz : 0 < act k (on d) 0 := Nat.pos_of_ne_zero (fun eq => miss (by simpa [eq] using h))
  have le := Nat.le_of_dvd nz ((Nat.dvd_add_iff_right part).mpr (Nat.dvd_trans period h))
  rw [suffixGrant k _ pos,Nat.min_eq_left (by omega)]

end Pinwheel.Collective.Repair
