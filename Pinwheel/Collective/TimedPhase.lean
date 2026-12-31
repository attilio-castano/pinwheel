import Pinwheel.Collective.MirrorMask

/-! A single unguarded command gives two open clocks in four.
Only one of the three possibly open ticks is guaranteed. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

def cell : Cell := {highDuration := 1, lowPins := Mirror.shade}

def pattern (i : Nat) : Pins := if i = 2 ∨ i = 3 then {} else Mirror.shade

structure Beat (x : Line) (t k : Nat) : Prop where
  pre : ∀ i, i+1 = t → ¬x i
  core : ∀ j, j ≤ k → x (t+4*j+1)
  gap : ∀ j, j < k → ¬x (t+4*j+3)

theorem waveform : Alternate.Pattern cell 4 pattern := by
  exact ⟨rfl,rfl,rfl,by decide,by decide +kernel⟩

theorem low (go : Alternate.Timed h cell f k) (ok : j ≤ k) (lo : f+4*j ≤ i)
    (hi : i ≤ f+4*j+1) : (h.state i).pins = Mirror.shade := by
  obtain ⟨_,start,out,_⟩ := go.wave waveform
  rcases show i = f+4*j ∨ i = f+4*j+1 by omega with rfl|rfl
  · cases j
    · exact start
    rename_i j
    rw [show f+4*(j+1) = f+4*j+4 by omega]
    exact out j (by omega) 4 (by decide) (by decide)
  exact out _ ok 1 (by decide) (by decide)

theorem shut (go : Alternate.Timed h cell f k) (ok : j ≤ k) :
    ¬quietPin h v lag (f+4*j+1) := by
  have := lag.prior (f+4*j+1)
  have := lag.now (f+4*j+1)
  have eq := low (i := lag.tick (f+4*j+1)) go ok (by omega) (by omega)
  have on : ∀ a : Fin 3, Mirror.shade.enabled[a.val]'a.isLt = true := by decide +kernel
  simp [quietPin,Lag.sees,output,eq,on]

theorem clock (go : Alternate.Timed h cell f k) (v : Fin 3) (lag : Lag) :
    Beat (quietPin h v lag) (f+2) k := by
  constructor
  · intro i bound
    rw [show i = f+4*0+1 by omega]
    exact shut (j := 0) go (by omega)
  · intro j ok
    let i := f+2+4*j+1
    have := lag.prior i
    have := lag.now i
    have eq := (go.wave waveform).2.2.1 j ok (lag.tick i-(f+4*j))
      (by dsimp [i] at *; omega) (by dsimp [i] at *; omega)
    rw [pattern,if_pos (by dsimp [i] at *; omega),
      show f+4*j+(lag.tick i-(f+4*j)) = lag.tick i by dsimp [i] at *; omega] at eq
    change quietPin h v lag i
    simp [quietPin,Lag.sees,output,eq]
  intro j lt
  rw [show f+2+4*j+3 = f+4*(j+1)+1 by omega]
  exact shut go lt

theorem Beat.share (pulse : Beat x t m) (size : d+k ≤ m) : Beat x (t+4*d) k := by
  constructor
  · intro i lo
    cases d
    · exact pulse.pre i (by omega)
    rename_i d
    rw [show i = t+4*d+3 by omega]
    exact pulse.gap _ (by omega)
  · intro j le
    rw [show t+4*d+4*j+1 = t+4*(d+j)+1 by omega]
    exact pulse.core _ (by omega)
  intro j lt
  rw [show t+4*d+4*j+3 = t+4*(d+j)+3 by omega]
  exact pulse.gap _ (by omega)

end Pinwheel.Collective.Timed
