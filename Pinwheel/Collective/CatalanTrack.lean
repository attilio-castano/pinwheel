import Pinwheel.Collective.Catalan

/-! Correctness of a shared frame on all starting phases. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

variable (a : Frame k b n w)

noncomputable def Frame.trace (a : Frame k b n w) (f : Map) (i : Int) : Nat → Int
  | 0 => b+i
  | t+1 => a.letter f t (a.trace f i t)

theorem Frame.pace (f i t) : a.trace f i t ≤ b+t+i := by
  induction t
  · simp [trace]
  rename_i t ih
  rw [trace]
  have := (a.date f t).move (a.trace f i t)
  omega

theorem Frame.here (h : a.Hold f t z) (lo : b+t ≤ z) (hi : z < b+t+k) :
    ∃ i j, Cell k i j ∧ f i ≤ j ∧ b+t+j < z ∧ z ≤ b+t+i ∧ a.spot i j = z := by
  obtain ⟨i,j,cell,selected,left,right,eq⟩ := h
  have := cell.low
  have := cell.high
  have same : a.spot i j = z := by
    rcases Int.le_total (a.spot i j) z with le | ge
    · have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
      omega
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  exact ⟨i,j,cell,selected,by omega,by omega,same⟩

theorem Frame.floor (hi : i < k) (lo : 0 ≤ i) (f t) : b+t ≤ a.trace f i t := by
  induction t
  · rw [trace]; omega
  rename_i t ih
  have := a.pace f i t
  rw [trace]
  unfold letter
  split
  · rename_i hold
    obtain ⟨r,s,cell,_,lt,_⟩ := a.here hold ih (by omega)
    have := cell.low
    omega
  omega

/-- A clamp for lower inputs lies behind the first place this
trajectory could be stopped. Until it passes, this input moves at full speed. -/
theorem Frame.pass (o : Rule k f) (lo : 0 ≤ r) (hi : r < k) (c : Cell k i j)
    (lower : i < r) (below : j < f r) (t : Nat) :
    a.trace f r t = b+t+r ∨ a.spot i j < a.trace f r t := by
  induction t
  · left; rw [trace]; omega
  rename_i t ih
  have step := (a.date f t).move (a.trace f r t)
  rw [trace]
  rcases ih with fast | passed
  · unfold letter
    split
    · rename_i hold
      obtain ⟨u,v,cu,chosen,_,right,pos⟩ := a.here hold (by omega) (by omega)
      have weak := o.mono r u lo (by omega) cu.high
      have := a.order _ _ _ _ c cu (by omega) (by omega)
      right; omega
    left; omega
  right; omega

theorem Frame.lower (o : Rule k f) (lo : 0 ≤ r) (hi : r < k) (t) :
    b+t+f r ≤ a.trace f r t := by
  induction t
  · have := o.valid r lo hi; rw [trace]; omega
  rename_i t ih
  rw [trace]
  unfold letter
  split
  · rename_i hold
    obtain ⟨i,j,c,hit,left,right,eq⟩ := a.here hold (a.floor hi lo f t) (by have := a.pace f r t; omega)
    by_cases below : j < f r
    · have small : i < r := by
        apply Int.lt_of_not_ge
        intro late
        have := o.mono r i lo late c.high
        omega
      have := a.pass o lo hi c small below t
      omega
    omega
  omega

theorem Frame.limit (c : Cell k i j) (hit : f i ≤ j) (t) :
    a.trace f i t ≤ max (a.spot i j) (b+t+j) := by
  induction t
  · rw [trace]; have := a.fits _ _ c; omega
  rename_i t ih
  have step := (a.date f t).move (a.trace f i t)
  rw [trace]
  by_cases must : a.trace f i t = a.spot i j ∧ b+t+j < a.spot i j
  · have pace := a.pace f i t
    have hold : a.Hold f t (a.trace f i t) :=
      ⟨i,j,c,hit,must.2,by omega,by rw [must.1]⟩
    unfold letter
    rw [if_pos hold]
    omega
  omega

theorem Frame.finish (o : Rule k f) (lo : 0 ≤ i) (hi : i < k) :
    a.trace f i n = b+n+f i := by
  apply Int.le_antisymm _ (a.lower o lo hi _)
  have valid := o.valid i lo hi
  by_cases full : i = f i
  · have := a.pace f i n; omega
  have c : Cell k i (f i) := ⟨valid.1,by omega,hi⟩
  have := a.limit c (Int.le_refl _) n
  have := a.fits _ _ c
  omega

noncomputable def Frame.word (f : Map) := (List.range n).map (a.letter f)

theorem Frame.valid (f d) (h : d ∈ a.word f) : Date k w d := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact a.date _ _

theorem Frame.run (o : Rule k f) (lo : 0 ≤ i) (hi : i < k) :
    Synthesis.run (a.word f) (b+i) = b+n+f i := by
  rw [← a.finish o lo hi]
  suffices h : ∀ t, Synthesis.run ((List.range t).map (a.letter f)) (b+i) = a.trace f i t from h n
  intro t; induction t
  · rfl
  rename_i t ih
  rw [List.range_succ,List.map_append,append,ih,trace]
  rfl

theorem Frame.serial (o : Rule k f) (q : Rule k g) {u : Nat} (next : Frame k (b+n) u w)
    (lo : 0 ≤ i) (hi : i < k) :
    Synthesis.run (a.word f ++ next.word g) (b+i) = b+n+u+seq f g i := by
  have := o.valid i lo hi
  rw [append,a.run o lo hi,next.run q (by omega) (by omega)]
  rfl

end Pinwheel.Collective.Catalan
