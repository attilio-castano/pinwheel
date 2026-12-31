import Pinwheel.Collective.DeadlineRead

/-! A meter converts an option count into a timestamp without reading the offers on a host. -/
namespace Pinwheel.Collective.Deadline

variable {A B D W d g i j k m n q r s t u x y Q : Nat}
  {gs us : List Nat} {b : Nat → Nat}
open Program.StreamingReady Pipeline Cycle Cadence SampleLine
open Strobe (Chip)
variable {I : Type} {a f δ : Nat} {p : Program} {h : Execution a p}
  {party : I → Chip a} {lags : I → Nat} {locals : I → List Bool}
  {low high : Fin 256}

structure Meter where
  low : Fin 256
  high : Fin 256
  credits : Nat
  extra : Nat

def Meter.listener (d : Meter) := hear d.low d.high

structure Config (A : Nat) (b : Nat → Nat) (Q n i : Nat) (d : Meter) : Prop where
  rate : d.listener.stride = 4*(A+i)
  tune : ∃ k, i < k ∧ d.credits+i = 2*n+k ∧
    4*(A+i)*k+d.extra = Q+b i+d.low.val

variable {meter : Meter}

theorem Config.spare (cfg : Config A b Q gs.length i meter) (h : Input A m gs) :
    Spectrum.bill (A+i) gs < meter.credits := by
  obtain ⟨_,_,_,_⟩ := cfg.tune
  have := h.bill i
  omega

theorem Config.stamp (cfg : Config A b Q gs.length i meter) (input : Input A m gs) :
    Stamp A b gs (epoch t A m gs.length Q + δ) i
      (Spectrum.stop t (width A m) (A+i) meter.credits gs δ meter.low + meter.extra) := by
  obtain ⟨k,big,funds,offset⟩ := cfg.tune
  let unused := meter.credits - Spectrum.bill (A+i) gs
  have spare : 0 < unused := Nat.sub_pos_of_lt (cfg.spare input)
  have cap : meter.low.val ≤ 4*(A+i) := by
    have rate := cfg.rate
    unfold Meter.listener hear Profile.stride at rate
    simp only at rate
    omega
  have haveTime := Nat.le_mul_of_pos_right (4*(A+i)) spare
  have eq : unused+i = k+ready (A+i) gs := by
    have := input.bill i
    unfold unused
    omega
  have delta := congrArg (4*(A+i)*·) eq
  rw [Nat.mul_add (4*(A+i)),Nat.mul_add (4*(A+i)) k] at delta
  unfold Stamp Spectrum.stop epoch
  rw [← Nat.mul_assoc 4 (A+i)]
  unfold unused at *
  omega

theorem Config.edge (cfg : Config A b Q gs.length i meter) (input : Input A m gs) (bound : i ≤ m)
    (bank : Ballot party locals lags f t (Spectrum.encode (width A m) gs))
    (first : Earliest lags δ) (wire : Tally.Line party h f)
    (entry : Reader meter.listener h f meter.credits meter.extra)
    (lead : f+meter.listener.gap ≤ t) :
    ∃ y, Stamp A b gs (epoch t A m gs.length Q + δ) i y ∧ Edge h (t+2) y := by
  have pos : 0 < A+i := by have := input.1; omega
  exact ⟨_,cfg.stamp input,Spectrum.alarmTail bank first wire entry lead pos cfg.rate
    (input.wide bound) input.2.1 (cfg.spare input)⟩

theorem chooseMeter (pos : 0 < A+i) (bound : A+i ≤ 128)
    (enough : 4*(A+i)*(i+1)+4 ≤ Q+b i)
    (fits : Q+b i+254 ≤ 4*(A+i)*(65535-2*n)) :
    ∃ meter l r, Config A b Q n i meter ∧ 0 < meter.credits ∧ meter.credits ≤ 65535 ∧
      meter.extra = (l : Fin 256).val+(r : Fin 256).val+4 := by
  obtain ⟨k,more,budget,low,high,l,r,tuned⟩ := tune pos bound enough
  have upper := Nat.le_of_mul_le_mul_left (Nat.le_trans budget fits) (show 0 < 4*(A+i) by omega)
  let d := Meter.mk low high (2*n+k-i) (l.val+r.val+4)
  refine ⟨d,l,r,⟨tuned.rate,k,more,?_,tuned.origin⟩,?_,?_,rfl⟩ <;> dsimp [d] <;> omega

end Pinwheel.Collective.Deadline
