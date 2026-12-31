import Pinwheel.Collective.MeterRange
import Pinwheel.Collective.MeterFrames

/-! Both the logical phase and the bill are recoverable from the same terminal BUSY fall. -/
namespace Pinwheel.Collective.Meter

open Cycle Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell)
open Histogram (marker Silent)

variable {a f t u n i j q : Nat} {p : Program} {h : Execution a p} {d : Profile}
variable {w : List Bool}
open Blocks

variable {k m : Nat} {u₁ u₂ : List Bool}
variable {s r L : Nat}

def date (t k s n : Nat) (w : List Bool) :=
  t+k*w.length+k*(s*(n-hits s 0 w) + act s w 0)

def report (t k s n m c : Nat) :=
  let steps := (c-(t+k*m))/k
  (n-steps/s, steps%s)

theorem carry (now : d.Live h t (k*q+r) n) (pos : 0 < n) (gap : d.gap = 2)
    (offset : r ≤ j) (small : j < k) (rate : d.stride = k*s) (rate' : 0 < s)
    (after : ∀ i, t+j ≤ i → d.matchAt h i) (row : p.fetch 1 = some .halt) :
    ∃ δ, δ ≤ j ∧ Fell h (t+k*(s*n+q)+δ) := by
  rw [Nat.mul_add,← Nat.mul_assoc,← rate]
  cases q
  · rw [Nat.mul_zero,Nat.zero_add] at now
    have le := Nat.le_mul_of_pos_right k rate'
    obtain ⟨δ,_,hi,done⟩ := later now pos gap offset (by omega) after row
    exact ⟨δ,hi,by simpa using done⟩
  rename_i q
  have next := now.until pos (Nat.le_refl _)
  rw [Nat.sub_self] at next
  refine ⟨r,offset,?_⟩
  rw [show t+(d.stride*n+k*(q+1))+r = t+(k*(q+1)+r)+d.stride*n by omega]
  apply drain next pos gap _ row
  intro i hi
  apply after
  rw [Nat.mul_succ] at hi
  omega

theorem Start.reported (cfg : Start d h f n) (lo : f+2 ≤ t) (gap : d.gap = 2)
    (rate : d.stride = k*s) (pos : 0 < s) (reserve : hits s 0 w < n)
    (before : ∀ i, f+2 ≤ i → i < t → d.matchAt h i = false)
    (during : Envelope d h t k j w)
    (after : ∀ i, t+k*w.length+j ≤ i → d.matchAt h i) :
    ∃ δ, δ ≤ j ∧ Fell h (date t k s n w+δ) := by
  obtain ⟨u,seen,ok⟩ := during.packed
  obtain ⟨eq,r,hi,phase⟩ := ok.lift pos 0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.zero_add,← rate] at eq phase
  have start := cfg.atData (by omega) (by rwa [gap] : f+d.gap ≤ t) (by rwa [gap])
  have pay : hits d.stride 0 u+(n-hits s 0 w) = n := by omega
  have out := (consume (show 0 < n-hits s 0 w by omega) seen (by rwa [pay])).1
  rw [phase,ok.width] at out
  exact carry out (by omega) gap hi during.1 rate pos after cfg.halt

theorem split (q : Nat) (pos : 0 < s) (small : r < k) (short : i < s) :
    ((k*(s*q+i)+r)/k/s, (k*(s*q+i)+r)/k%s) = (q,i) := by
  rw [Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt small,Nat.add_zero,
    Nat.mul_add_div pos,Nat.div_eq_of_lt short,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt short]

theorem read (pos : 0 < s) (reserve : hits s 0 w ≤ n) (small : r < k) :
    report t k s n w.length (date t k s n w+r) = (hits s 0 w,act s w 0) := by
  unfold report date
  rw [Nat.add_assoc (t+k*w.length),Nat.add_sub_cancel_left]
  have eq := split (n-hits s 0 w) pos small (closed w pos)
  simp only [Prod.mk.injEq] at eq
  simp only [eq]
  rw [Nat.sub_sub_self reserve]

theorem Start.readable (cfg : Start d h f n) (lo : f+2 ≤ t) (gap : d.gap = 2)
    (rate : d.stride = k*s) (pos : 0 < s) (reserve : hits s 0 w < n)
    (before : ∀ i, f+2 ≤ i → i < t → d.matchAt h i = false)
    (during : Envelope d h t k j w)
    (after : ∀ i, t+k*w.length+j ≤ i → d.matchAt h i) :
    ∃ c, Fell h c ∧ c < t+k*w.length+d.stride*(n+1) ∧
      report t k s n w.length c = (hits s 0 w,act s w 0) := by
  obtain ⟨δ,b,done⟩ := cfg.reported lo gap rate pos reserve before during after
  have small := during.1
  refine ⟨_,done,?_,read pos (Nat.le_of_lt reserve) (by omega)⟩
  have phase := closed w pos
  have eq : s*(n-hits s 0 w)+act s w 0 < s*(n+1) := by
    have := Nat.mul_le_mul_left s (Nat.sub_le n (hits s 0 w))
    rw [Nat.mul_succ]
    omega
  have bound := Nat.mul_le_mul_left k eq
  rw [Nat.mul_succ,← Nat.mul_assoc,← rate] at bound
  unfold date
  omega

end Pinwheel.Collective.Meter
