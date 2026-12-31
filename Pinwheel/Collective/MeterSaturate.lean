import Pinwheel.Collective.MeterReport

/-! No spare credit is needed if the full data trace is at most N strides long. -/
namespace Pinwheel.Collective.Meter

open Cycle Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell)
open Histogram (marker Silent)

variable {a f t u n i j q : Nat} {p : Program} {h : Execution a p} {d : Profile}
variable {w : List Bool}
open Blocks

variable {k m : Nat} {u₁ u₂ : List Bool}
variable {s r L : Nat}

theorem saturated (seen : Reads d h t w) (gap : d.gap = 2)
    (row : p.fetch 1 = some .halt) (now : d.Live h t q n) (pos : 0 < n)
    (full : hits d.stride q w = n) (len : w.length ≤ q+d.stride*n) :
    Fell h (t+w.length+act d.stride w q) := by
  induction w generalizing t q n
  · simp [hits] at full
    omega
  rename_i b w ih
  have head : d.matchAt h t = b := seen 0 (by simp)
  have tail : Reads d h (t+1) w := by
    intro i hi
    rw [show t+1+i = t+(i+1) by omega]
    exact seen (i+1) (by simpa using hi)
  rw [hits] at full
  rw [List.length_cons] at len
  by_cases finish : hits d.stride (tick d.stride q b) w = 0
  · have bit : (q == 0 && b) = true := by
      cases h : (q == 0 && b) <;> simp [h,finish] at full ⊢ <;> omega
    rw [finish,bit] at full
    have one : n = 1 := full.symm
    obtain ⟨rfl,rfl⟩ : q = 0 ∧ b = true := by simpa using bit
    subst n
    have done := (now.finish ⟨Nat.le_refl _,head,fun _ _ _ => by omega⟩ row).1
    have fit : (true :: w).length ≤ d.stride := by simpa using len
    have first : First (true :: w) 0 0 := ⟨Nat.le_refl _,rfl,fun _ _ _ => by omega⟩
    rw [(first.pay fit).2]
    rw [Profile.wake,gap] at done
    rw [show t+(true::w).length+(d.stride+0-(true::w).length) = t+d.stride+2-2 by omega]
    exact done
  let m := hits d.stride (tick d.stride q b) w
  have more : 0 < m := Nat.pos_of_ne_zero finish
  have active : d.Live h (t+1) (tick d.stride q b) m := by
    refine ⟨?_,stays now.1 pos now.2⟩
    rw [← head]
    apply Profile.advance more
    rw [head,show (q == 0 && b).toNat + m = n from full]
    exact now.1
  rw [List.length_cons,cons,show t+(w.length+1)=t+1+w.length by omega]
  apply ih tail active more rfl
  change (q == 0 && b).toNat + m = n at full
  unfold tick
  split
  · rename_i hit
    rw [hit] at full
    have z : q = 0 := by simpa using (Bool.and_eq_true _ _ |>.mp hit).1
    rw [← full,Nat.mul_add,show Bool.toNat true = 1 from rfl,Nat.mul_one,z] at len
    omega
  rename_i no
  simp [no] at full
  rw [full]
  omega

theorem Start.complete (cfg : Start d h f n) (lo : f+2 ≤ t) (gap : d.gap = 2)
    (rate : d.stride = k*s) (pos : 0 < s) (load : 0 < n)
    (enough : hits s 0 w ≤ n) (duration : w.length ≤ s*n)
    (before : ∀ i, f+2 ≤ i → i < t → d.matchAt h i = false)
    (during : Envelope d h t k j w)
    (after : ∀ i, t+k*w.length+j ≤ i → d.matchAt h i) :
    ∃ δ, δ ≤ j ∧ Fell h (date t k s n w+δ) := by
  rcases Nat.eq_or_lt_of_le enough with full|spare
  case inr => exact cfg.reported lo gap rate pos spare before during after
  obtain ⟨u,seen,ok⟩ := during.packed
  obtain ⟨eq,r,hi,phase⟩ := ok.lift pos 0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.zero_add,← rate] at eq phase
  have start := cfg.atData load (by rwa [gap] : f+d.gap ≤ t) (by rwa [gap])
  have fit := Nat.mul_le_mul_left k duration
  rw [← Nat.mul_assoc,← rate,← ok.width] at fit
  have done := saturated seen gap cfg.halt start load (eq.trans full) (by omega)
  refine ⟨r,hi,?_⟩
  rw [date,full,Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.add_assoc _ (_*_),← phase,← ok.width]
  exact done

end Pinwheel.Collective.Meter
