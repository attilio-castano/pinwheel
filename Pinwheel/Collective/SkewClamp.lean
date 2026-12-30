import Pinwheel.Collective.SkewWave

/-! A common clamp for both banks. Each release is two ticks.
One tick of lag preserves the nominal second tick. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}

def clamp : Cell := {lowDuration := 6, highDuration := 1, lowPins := {enabled := 7}}

def Clamp (h : Execution bus p) (t n : Nat) := Alternate.Timed h clamp t n

def mask (h : Execution bus p) (v : Fin 3) (d : Lag) : Line :=
  d.sees (fun i => high h i v)

theorem Clamp.wave (go : Clamp h t n) :
    (∀ i, i < t → (h.state i).pins = {}) ∧ (h.state t).pins = clamp.lowPins ∧
    (∀ j, j ≤ n → ∀ d, 0 < d → d ≤ 10 →
      (h.state (t+10*j+d)).pins = if d = 8 ∨ d = 9 then {} else clamp.lowPins) ∧
    Feedback.Drain.Fell h (t+10*(n+1)) := by
  have code : Alternate.Pattern clamp 10 (fun d => if d = 8 ∨ d = 9 then {} else clamp.lowPins) := by
    exact ⟨rfl,rfl,rfl,by decide,by decide +kernel⟩
  exact Alternate.Timed.wave go code

theorem Clamp.before (go : Clamp h t n) (lt : i < t) : mask h v lag i := by
  rw [mask,Lag.sees,high,go.wave.1 _ (Nat.lt_of_le_of_lt (lag.now i) lt)]
  simp

theorem Clamp.low (go : Clamp h t n) (le : j ≤ n)
    (lo : t+10*j ≤ i) (hi : i < t+10*j+8) : ¬high h i v := by
  have eq : (h.state i).pins = clamp.lowPins := by
    rcases Nat.eq_or_lt_of_le lo with rfl|gt
    · cases j
      · exact go.wave.2.1
      rename_i j
      have edge := go.wave.2.2.1 j (by omega) 10 (by decide) (by decide)
      rwa [if_neg (by omega),show t+10*j+10 = t+10*(j+1) by omega] at edge
    have pos := go.wave.2.2.1 j le (i-(t+10*j)) (by omega) (by omega)
    rwa [if_neg (by omega),show t+10*j+(i-(t+10*j)) = i by omega] at pos
  rw [high,eq]
  have : ∀ v : Fin 3, clamp.lowPins.enabled[v.val]'v.isLt ≠ false := by decide +kernel
  exact this v

theorem Clamp.shut (go : Clamp h t n) (le : j ≤ n)
    (lo : t+10*j < i) (hi : i < t+10*j+8) : ¬mask h v lag i := by
  have := lag.prior i
  have := lag.now i
  exact go.low (i := lag.tick i) le (by omega) (by omega)

theorem Clamp.pass (go : Clamp h t n) (le : j ≤ n) :
    mask h v lag (t+10*j+9) := by
  let i := lag.tick (t+10*j+9)
  have lo : t+10*j+9 ≤ i+1 := lag.prior _
  have hi : i ≤ t+10*j+9 := lag.now _
  have on := go.wave.2.2.1 j le (i-(t+10*j)) (by omega) (by omega)
  rw [if_pos (by omega),show t+10*j+(i-(t+10*j)) = i by omega] at on
  change high h i v
  rw [high,on]
  simp

end Pinwheel.Collective.Skew
