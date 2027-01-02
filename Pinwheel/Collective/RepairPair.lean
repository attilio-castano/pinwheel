import Pinwheel.Collective.RepairClosed

/-! Two isolated openings prime an arbitrarily long run of joint losses. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

def window (k d L : Nat) := on k ++ [false] ++ on (d-k-1) ++ [false] ++ on (L-d)

def pairWord (k d L : Nat) := window k d L ++ off (L-1)

theorem votes (lt : k < d) (large : d < L) : (window k d L).count true = L-1 := by
  simp [window,on]
  omega

theorem first (pos : 0 < k) : loss k (window k d L) ≤ 1 := by
  rw [window,reject pos,update pos,reject pos,update pos,noOpen]
  have a : k ∣ (on k).count true + 0 := by simp [on]
  rw [unchanged.mpr a]
  exact (move _ _ 0).2

theorem atSecond (lt : k < d) (one : 0 < k) (large : d ≤ x) :
    loss x (window k d L) = step x (d-1) 1 := by
  have pos : 0 < x := by omega
  rw [window,reject pos,update pos,reject pos,update pos,noOpen]
  have a : ¬x ∣ (on k).count true + 0 := by
    simp [on]
    exact fun y => False.elim (by have := Nat.le_of_dvd one y; omega)
  rw [show step x ((on k).count true) 0 = 1 from if_neg a]
  simp [on]
  congr 1
  omega

theorem second (lt : k < d) (one : 0 < k) : loss d (window k d L) = 1 := by
  rw [atSecond lt one (Nat.le_refl _),unchanged]
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.dvd_refl _

theorem third (lt : k < d) (one : 0 < k) (large : d < L) : loss L (window k d L) = 2 := by
  rw [atSecond lt one (Nat.le_of_lt large)]
  apply if_neg
  rw [Nat.sub_add_cancel (by omega)]
  exact fun y => False.elim (by have := Nat.le_of_dvd (show 0 < d by omega) y; omega)

theorem recover (wide : 1 < x) (len : x ∣ L) (count : w.count true = L-1)
    (cheap : loss x w ≤ 1) (large : 1 < L) : Closed x (w++off (L-1)) 1 := by
  have eq : w.count true + loss x w + (1-loss x w) = L := by omega
  have h := finish (show 1-loss x w < x by omega) (show 1-loss x w ≤ L-1 by omega) w (eq.symm ▸ len)
  rwa [show loss x w + (1-loss x w) = 1 by omega] at h

theorem expensive (wide : 1 < L) (count : w.count true = L-1)
    (price : loss L w = 2) : Closed L (w++off (L-1)) (L+1) := by
  have eq : w.count true + loss L w + (L-1) = L+L := by omega
  have h := finish (show L-1 < L by omega) (Nat.le_refl _) w (by rw [eq]; exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _))
  rwa [show loss L w + (L-1) = L+1 by omega] at h

structure Segment (k d L : Nat) (w : List Bool) (a b j : Nat) : Prop where
  aPrice : Closed k w a
  bPrice : Closed d w b
  joint : Closed L w j
  count : w.count false = j

theorem Segment.flip (s : Segment k d L w a b j) : Segment d k L w b a j := by
  exact ⟨s.bPrice,s.aPrice,s.joint,s.count⟩

theorem Apart.primed (h : Apart k d) (lt : k < d) (l : L = k.lcm d) :
    Segment k d L (pairWord k d L) 1 1 (L+1) ∧ (pairWord k d L).length = 2*L := by
  have lo := h.size.1
  have hi : d < L := by rw [l,Nat.lcm_comm]; exact h.flip.size.2.1
  have a := votes lt hi
  have pos : 0 < k := by omega
  refine ⟨⟨recover lo (l.symm ▸ Nat.dvd_lcm_left _ _) a (first pos) (by omega),?_,expensive (by omega) a (third lt pos hi),?_⟩,?_⟩
  · apply recover (by omega) (l.symm ▸ Nat.dvd_lcm_right _ _) a _ (by omega)
    exact Nat.le_of_eq (second lt pos)
  · simp [pairWord,window,on,off,List.count_replicate]
    omega
  simp [pairWord,window,on,off]
  omega

theorem Apart.common (h : Apart k d) (l : L = k.lcm d) :
    ∃ w, Segment k d L w 1 1 (L+1) ∧ w.length = 2*L := by
  rcases Nat.lt_trichotomy k d with lt|same|gt
  · exact ⟨_,h.primed lt l⟩
  · exact False.elim (h.one (by rw [same]; exact Nat.dvd_refl _))
  rw [Nat.lcm_comm] at l
  obtain ⟨s,size⟩ := h.flip.primed gt l
  exact ⟨_,s.flip,size⟩

end Pinwheel.Collective.Repair
