import Pinwheel.Collective.DeadlineMeter

/-! The first physical timestamp realizes the maximum score, including feasibility and slack. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Program.StreamingReady Pipeline Cycle Cadence SampleLine
open Strobe (Chip)
variable {I : Type} {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}
open Skew
open Allocation (quietPin)
variable {ys : Nat → Nat}

def Earliest (ys : Nat → Nat) (m i : Nat) :=
  i ≤ m ∧ ∀ j, j ≤ m → ys i ≤ ys j

theorem Stamp.clipped (eq : Stamp A b gs x i y) : signal A b gs i = x-y := by
  unfold Stamp at eq
  unfold signal score lack
  rw [Nat.mul_sub]
  omega

theorem race (input : Input A m gs) (ref : b 0 = 0)
    (eq : ∀ j, j ≤ m → Stamp A b gs x j (ys j)) :
    ∃ i, Earliest ys m i ∧ Wins A m b gs i ∧ ys i + signal A b gs i = x := by
  have base := eq 0 (Nat.zero_le _)
  unfold Stamp at base
  simp [ref,input.sentinel] at base
  obtain ⟨i,top⟩ := win A m b gs
  have bound := (eq i top.1).clipped
  by_cases early : ys i ≤ x
  · refine ⟨i,⟨top.1,?_⟩,top,by omega⟩
    intro j hj
    have := top.2 j hj
    have := (eq j hj).clipped
    omega
  refine ⟨0,⟨Nat.zero_le _,?_⟩,⟨Nat.zero_le _,?_⟩,?_⟩
  · intro j hj
    have := top.2 j hj
    have := (eq j hj).clipped
    omega
  · intro j hj
    have := top.2 j hj
    omega
  rw [(eq 0 (by omega)).clipped,base]
  omega

theorem Config.early {meter : Meter} (cfg : Config A b Q gs.length i meter)
    (input : Input A m gs) :
    t+2 ≤ Spectrum.stop t (width A m) (A+i) meter.credits gs δ meter.low + meter.extra := by
  have spare := cfg.spare input
  have floor := Nat.le_mul_of_pos_right (4*(A+i)) (Nat.sub_pos_of_lt spare)
  have rate := cfg.rate
  simp only [Meter.listener,hear,Profile.stride] at rate
  unfold Spectrum.stop
  rw [← Nat.mul_assoc 4 (A+i)]
  omega

end Pinwheel.Collective.Deadline
