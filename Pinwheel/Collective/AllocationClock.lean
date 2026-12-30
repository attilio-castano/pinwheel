import Pinwheel.Collective.AllocationSignals

/-! One nine-low two-high unguarded command supplies three separate
clock wires. A later pipeline stage uses a suffix of the same train. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}

def strobe : Cell := {lowDuration := 8, highDuration := 1, lowPins := {enabled := 7}}

def Timed (h : Execution bus p) (t m : Nat) := Alternate.Timed h strobe t m

theorem Timed.wave (go : Timed h t m) (le : j ≤ m) (lo : 0 < d) (hi : d ≤ 12) :
    (h.state (t+12*j+d)).pins = if d = 10 ∨ d = 11 then {} else strobe.lowPins := by
  have waveform : Alternate.Pattern strobe 12
      (fun u => if u = 10 ∨ u = 11 then {} else strobe.lowPins) :=
    ⟨rfl,rfl,rfl,by decide,by decide +kernel⟩
  exact (Alternate.Timed.wave go waveform).2.2.1 j le d lo hi

theorem Timed.shut (go : Timed h t m) (le : j ≤ m)
    (lo : t+12*j+2 ≤ i) (hi : i < t+12*j+10) : ¬quietPin h v lag i := by
  have := lag.prior i
  have := lag.now i
  have pins := go.wave (d := lag.tick i - (t+12*j)) le (by omega) (by omega)
  rw [if_neg (by omega),show t+12*j+(lag.tick i-(t+12*j)) = lag.tick i by omega] at pins
  have on : ∀ a : Fin 3, strobe.lowPins.enabled[a.val]'a.isLt = true := by decide +kernel
  simp [quietPin,Lag.sees,output,pins,on]

theorem Timed.beat (go : Timed h t m) (v : Fin 3) (lag : Lag) :
    Beat (quietPin h v lag) (t+10) (m+1) := by
  constructor
  · exact fun _ lo hi => go.shut (j := 0) (by omega) (by omega) (by omega)
  · intro j lt
    let i := t+10+12*j+1
    have lo := lag.prior i
    have hi := lag.now i
    have pins := go.wave (j := j) (d := lag.tick i-(t+12*j)) (by omega) (by dsimp [i] at *; omega)
      (by dsimp [i] at *; omega)
    rw [if_pos (by dsimp [i] at *; omega),
      show t+12*j+(lag.tick i-(t+12*j)) = lag.tick i by dsimp [i] at *; omega] at pins
    change quietPin h v lag i
    simp [quietPin,Lag.sees,output,pins]
  intro j fit i lo hi
  by_cases later : t+12*(j+1)+2 ≤ i
  · exact go.shut (j := j+1) (by omega) later (by omega)
  have := lag.prior i
  have := lag.now i
  have pins : (h.state (lag.tick i)).pins = strobe.lowPins := by
    rcases show lag.tick i = t+12*j+12 ∨ lag.tick i = t+12*(j+1)+1 by omega with h0|h1
    · rw [h0,go.wave (by omega) (by decide) (by decide),if_neg (by decide)]
    rw [h1,go.wave (by omega) (by decide) (by decide),if_neg (by decide)]
  have on : ∀ a : Fin 3, strobe.lowPins.enabled[a.val]'a.isLt = true := by decide +kernel
  simp [quietPin,Lag.sees,output,pins,on]

theorem Beat.tail (clock : Beat x t (m+1)) (fit : 0 < m) : Beat x (t+12) m := by
  constructor
  · exact fun _ lo hi => clock.gap 0 (by omega) _ (by omega) (by omega)
  · intro j lt
    rw [show t+12+12*j+1 = t+12*(j+1)+1 by omega]
    exact clock.pulse _ (by omega)
  intro j lt i lo hi
  exact clock.gap (j+1) (by omega) i (by omega) (by omega)

end Pinwheel.Collective.Allocation
