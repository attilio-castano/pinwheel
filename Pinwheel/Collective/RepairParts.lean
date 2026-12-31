import Pinwheel.Collective.RepairPair

/-! Assemble extremizers from reset frames and a single unfinished word. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

theorem Weights.side (h : Weights k d g L α β) (sep : Apart k d) :
    Segment k d L (pulse L (g*α)) g 0 (g*α) ∧ (pulse L (g*α)).length = L := by
  have left : k ∣ L := h.l.symm ▸ Nat.dvd_lcm_left k d
  have right : d ∣ L := h.l.symm ▸ Nat.dvd_lcm_right k d
  have lt := h.small
  refine ⟨⟨?_,frameZero h.right right h.kd,frameAll lt,?_⟩,?_⟩
  · apply frame (by rw [h.h]; exact sep.size.2.2) (Nat.le_mul_of_pos_right _ h.pos)
    have eq : g*β = (g-1)*L + (L-g*α+g) := by
      have a := congrArg (g*·) h.total
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at a
      rw [Nat.sub_mul,Nat.one_mul]
      have := Nat.le_mul_of_pos_left L h.base.1
      omega
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd left (g-1))).mpr (eq ▸ h.dk)
  · simp [pulse,on,off,List.count_replicate]
  simp [pulse,on,off]
  omega

theorem Segment.repeat (h : Weights k d g L α β) (s : Segment k d L w a b j) (n : Nat) :
    Segment k d L (repeatWord w n) (a*n) (b*n) (j*n) := by
  exact ⟨s.aPrice.times h.left n,s.bPrice.times h.right n,s.joint.times h.base.2 n,by rw [repeatCount,s.count]⟩

theorem Segment.concat (h : Weights k d g L α β) (s : Segment k d L w a b j)
    (t : Segment k d L u x y z) : Segment k d L (w++u) (a+x) (b+y) (j+z) := by
  exact ⟨s.aPrice.join h.left t.aPrice,s.bPrice.join h.right t.bPrice,s.joint.join h.base.2 t.joint,
    by rw [List.count_append,s.count,t.count]⟩

def lastPart (d r : Nat) := if r=0 then [] else on d ++ off r

def priceLength (d g L a b : Nat) :=
  2*L*b+L*((a-b)/g)+(if (a-b)%g=0 then 0 else d+(a-b)%g)

theorem Weights.remain (h : Weights k d g L α β) (sep : Apart k d) (small : r < g) :
    loss k (lastPart d r) = r ∧ loss d (lastPart d r) = 0 ∧ loss L (lastPart d r) = r ∧
    (lastPart d r).count false = r ∧ (lastPart d r).length = if r=0 then 0 else d+r := by
  by_cases z : r=0
  · simp [lastPart,z,loss]
  have a : g ∣ k := h.h.symm ▸ Nat.gcd_dvd_left k d
  have b : g ∣ d := h.h.symm ▸ Nat.gcd_dvd_right k d
  have c : g ∣ L := Nat.dvd_trans a (h.l.symm ▸ Nat.dvd_lcm_left k d)
  have miss : ¬L ∣ d := fun e => sep.one (Nat.dvd_trans (h.l.symm ▸ Nat.dvd_lcm_left k d) e)
  rw [lastPart,if_neg z,if_neg z]
  refine ⟨leftover h.left a b sep.one small,?_,leftover h.base.2 c b miss small,?_,?_⟩
  · rw [suffixGrant d _ h.right,Cycle.turn h.right,Nat.min_zero]
  · simp [on,off,List.count_replicate]
  simp [on,off]

theorem Weights.frames (h : Weights k d g L α β) (sep : Apart k d) (b n : Nat) :
    ∃ w, Segment k d L w (b+g*n) b ((L+1)*b+(g*α)*n) ∧ w.length = 2*L*b+L*n := by
  obtain ⟨v,s,l⟩ := sep.common h.l
  obtain ⟨t,m⟩ := h.side sep
  have run := Segment.concat h (Segment.repeat h s b) (Segment.repeat h t n)
  rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at run
  exact ⟨_,run,by rw [List.length_append,repeatSize,repeatSize,l,m]⟩

end Pinwheel.Collective.Repair
