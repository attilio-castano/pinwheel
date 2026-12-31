import Pinwheel.Collective.TeamOscillator

/-! Two clocks of setup at a passive net. One guaranteed core,
one uncertain sample on either side, then silence to the next plan. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew
open Strobe hiding hits
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}
variable {low high : Fin 256} {width : Nat}

structure Gate (x : Line) (t q width n : Nat) : Prop where
  pre : ∀ i, t ≤ i+1 → i < t → ¬ x i
  high : ∀ j, j ≤ n → ∀ i, t+q*j+1 ≤ i → i < t+q*j+width → x i
  low : ∀ j, j < n → ∀ i, t+q*j+width+1 ≤ i → i < t+q*(j+1) → ¬ x i
  idle : ∀ i, t+q*n+width+2 ≤ i → x i

theorem gate (go : Alternate.Timed h (trainCell low high) f n)
    (span : low.val+high.val+3 = q) (size : high.val+1 = width)
    (start : f+low.val+2 = t) (margin : 0 < low.val)
    (v : Fin 3) (lag : Lag) : Gate (quietPin h v lag) t q width n := by
  have on : ∀ a : Fin 3, Mirror.shade.enabled[a.val]'a.isLt = true := by decide +kernel
  constructor
  · intro i lo hi
    have := lag.now i
    have := lag.prior i
    have e := wave go span (j := 0) (i := lag.tick i) (Nat.zero_le _)
      (by omega) (by omega)
    rw [if_neg (by omega)] at e
    simp [quietPin,Lag.sees,output,e,on]
  · intro j fit i lo hi
    have := lag.now i
    have := lag.prior i
    have e := wave go span (i := lag.tick i) fit (by omega) (by omega)
    rw [if_pos (by omega)] at e
    simp [quietPin,Lag.sees,output,e]
  · intro j fit i lo hi
    have := lag.now i
    have := lag.prior i
    rw [Nat.mul_succ] at hi
    have e := wave go span (i := lag.tick i) (j := j+1) fit
      (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ]; omega)
    rw [if_neg (by rw [Nat.mul_succ]; omega)] at e
    simp [quietPin,Lag.sees,output,e,on]
  intro i lo
  have := lag.prior i
  have done := (go.completed (pattern low high)).2.2.2.2
  rw [span,Nat.mul_succ] at done
  simp [quietPin,Lag.sees,output,done (lag.tick i) (by omega)]

end Pinwheel.Collective.Team
