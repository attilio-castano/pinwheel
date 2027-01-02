import Pinwheel.Collective.AllocationClock

/-! The same symbol can carry the next bid and sample the previous
award. The last symbol is a one. The first sample is ignored. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}
open Alternate (Served Source released high Closed returned)
variable {s : Source bus} {rx : Bool}

def word (rx : Bool) : Cell :=
  {lowDuration := 3, highDuration := 6, transmit := true, receive := rx, txEnableMode := true}

def offer (s : Source bus) (d : Lag) : Line := d.sees (released s 0)

structure Sends (s : Source bus) (rx : Bool) (t n : Nat) (z : Stream) : Prop where
  tail : Tail n 0 z
  tx : ∃ u, u+7 = t ∧ Served s (word rx) u (n+1)
  data : ∀ j, j ≤ n → (s.data j ↔ z j)

theorem word.size (rx : Bool) : Span.size (word rx) = 12 := by
  rfl

theorem word.pins (rx : Bool) : ∀ last x : Bool, ∀ j : Fin 12,
    let level := (Span.pins (word rx) last x)[j.val]?.getD {}
    (!level.enabled[0]) = (x || decide (j.val = 11)) := by
  cases rx <;> decide +kernel

theorem active (go : Served s (word rx) t n) (lt : j < n) (lo : 0 < d) (hi : d < 12) :
    released s 0 (t+12*j+d) ↔ s.data j := by
  let o : Fin 12 := ⟨d-1,by omega⟩
  have pins := word.pins rx (decide (n = j+1)) (s.data j) o
  have on := go.drive lt (d := o.val) (by cases rx <;> exact o.isLt)
  rw [word.size,show t+12*j+1+o.val = t+12*j+d by dsimp [o]; omega] at on
  rw [←on,decide_eq_false (show o.val ≠ 11 by dsimp [o]; omega),Bool.or_false] at pins
  simpa [released,high] using congrArg (fun v => v = true) pins

theorem Sends.high (go : Sends s rx t n z) (lag : Lag)
    (lo : t+12*j ≤ i) (hi : i < t+12*j+3) :
    offer s lag i ↔ z j := by
  obtain ⟨u,rfl,served⟩ := go.tx
  have := lag.prior i
  have := lag.now i
  rw [offer,Lag.sees]
  by_cases le : j ≤ n
  · rw [show lag.tick i = u+12*j+(lag.tick i-(u+12*j)) by omega,
      active served (by omega) (by omega) (by omega),go.data j le]
  exact iff_of_true (served.after (by rw [word.size]; omega) _) ((go.tail j (by omega)).mpr (by omega))

theorem Sends.line (go : Sends s rx t n z) (lag : Lag) :
    Carries (offer s lag) t m z := by
  intro j _
  exact ⟨(go.high lag (by omega) (by omega)).mpr,
    fun no i lo hi => mt (go.high lag lo hi).mp no⟩

end Pinwheel.Collective.Allocation
