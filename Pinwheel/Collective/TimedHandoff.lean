import Pinwheel.Collective.TimedWindow

/-! Local optimum with an independent one-tick poll offset and
one-tick path delay. Each stage regenerates the same aperture. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

def arrives (s j : Nat) := s ≤ j

structure Fires (h : Execution bus p) (t j d : Nat) : Prop where
  skew : d < 2
  alarm : Alternate.Edge h t (t+4*j+4+d)
  low : ∀ i, t+1 ≤ i → i < t+4*j+4+d → (h.state i).pins = Mirror.shade
  high : Resting h (t+4*j+4+d)

def Fit (period step : Nat) :=
  ∀ j i d l, d < 2 → l < 2 →
    Aperture (arrives (period*j+4+d+l)) (step+period*i) (j ≤ i)

theorem frontier : Fit q s ↔ 5 ≤ s ∧ s ≤ q+1 := by
  constructor
  · intro fits
    have on := (fits 0 0 1 1 (by decide) (by decide)).core (Nat.le_refl _)
    have off := (fits 1 0 0 0 (by decide) (by decide)).block (by decide)
      (s+2) (by omega) (by omega)
    simp only [arrives,Nat.mul_one,Nat.mul_zero] at on off
    omega
  rintro ⟨a,b⟩ j i d l lo hi
  constructor
  · intro le
    have := Nat.mul_le_mul_left q le
    unfold arrives
    omega
  intro lt u left right
  have := Nat.mul_le_mul_left q (show i+1 ≤ j by omega)
  rw [Nat.mul_succ] at this
  unfold arrives
  omega

theorem Fires.handoff (done : Fires h t j d) (v : Fin 3) (lag : Lag) :
    Signal (quietPin h v lag) (t+5) (arrives j) := by
  have := done.skew
  intro i
  constructor
  · intro le
    unfold arrives at le
    have := lag.prior (t+5+4*i+1)
    simp [quietPin,Lag.sees,output,done.high (lag.tick (t+5+4*i+1)) (by omega)]
  intro lt u left right
  unfold arrives at lt
  have := lag.prior u
  have := lag.now u
  have on : ∀ v : Fin 3, Mirror.shade.enabled[v.val]'v.isLt = true := by decide +kernel
  simp [quietPin,Lag.sees,output,done.low (lag.tick u) (by omega) (by omega),on]

end Pinwheel.Collective.Timed
