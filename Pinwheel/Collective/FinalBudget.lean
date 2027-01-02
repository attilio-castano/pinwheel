import Pinwheel.Collective.FinalWire

/-! Count cold clocks and command slots with the specific
parallel quad scripts. This is a scheduling theorem. Acceptance
of the host packets is a separate condition of the pin check. -/
namespace Pinwheel.Collective.Compatibility.Final

open Blackboard Program.StreamingReady Pipeline

def boot := 1 + 6*245
def drain := 2*248 + 245
def cold (k : Nat) := boot + stop k + drain
def beginTX (j : Nat) := if j = 0 then 245 else 241+256*j
def posted (i : Nat) := beginTX (i/64) + 92 + i%64/32
def chunks (k : Nat) := (k+63)/64

/-- Per party. Six writes/commit frames per endpoint, four starts,
two streams of 64-bit frames, one read and one ack, four releases. -/
def commands (k : Nat) := 4*6 + 4 + 2*chunks k + 2 + 4

variable {j i k d : Nat}

theorem length (k : Nat) : cold k = 4*k+2562 := by
  unfold cold boot stop final base drain
  omega

theorem slots (j : Nat) : 245 ≤ beginTX j ∧ beginTX j+248 ≤ beginTX (j+1) := by
  unfold beginTX
  split <;> split <;> omega

theorem bandwidth (i : Nat) : posted i ≤ base i ∧
    (64 ≤ i → posted i+4 ≤ base i) := by
  unfold posted beginTX base
  split <;> omega

/-- At the next admission even the previous second pop, if
made at the first reservation of its 32-bit block, is long past. -/
theorem lastPop (j : Nat) : base (64*j+32)+120 ≤ beginTX (j+1)+90 := by
  simp [base, beginTX]
  omega

theorem lastCommand (valid : j < chunks k) :
    max (stop k) (beginTX j+248) + 245 ≤ stop k+drain := by
  unfold beginTX chunks stop drain final base at *
  split <;> omega

variable {a : Nat} {p : Program} {h : Execution a p} {log : Ledger h}
variable {v : Bool} {x : Local k}

structure Posted (log : Ledger h) (v : Bool) (x : Local k) : Prop where
  credit : ∀ i, i < k → (payload v x).take (i+1) <+: (log.record (posted i)).accepted
  quiet : ∀ j, 337 ≤ j → j < base k → (h.input j).command = 0

theorem Posted.supplied (q : Posted log v x) : log.Supplied 337 4 [] (payload v x) := by
  intro i low
  have lt : i < k := by simpa [payload] using low
  rw [List.nil_append]
  suffices more : ∀ j, posted i ≤ j → j ≤ base i →
      (log.record (posted i)).accepted <+: (log.record j).accepted from
    (q.credit _ lt).trans (more _ (bandwidth i).1 (Nat.le_refl _))
  intro j lower upper
  induction lower
  · exact List.prefix_refl _
  rename_i j lo ih
  have start : 337 ≤ posted i := by unfold posted; have := (slots (i/64)).1; omega
  change posted i ≤ j at lo
  have quiet := q.quiet j (by omega) (by unfold base at *; omega)
  apply List.IsPrefix.trans (ih (by omega))
  rw [Ledger.record]
  simp [BitTrace.step, (h.runtime j).1, quiet, BitTrace.clock]

theorem serial {u : Plan 31 (Local k)} (some : 0 < k)
    (ok : u.Correct Good) (room : Plan.fits 1 u d) : 5*k+1 ≤ d := by
  have strict := lower (u := u) (by decide) some ok room
  change (2^5)^k < 2^d at strict
  rw [← Nat.pow_mul] at strict
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp strict

theorem crossover (k : Nat) : cold k < 5*k+1 ↔ 2562 ≤ k := by
  rw [length]
  omega

theorem faster {u : Plan 31 (Local k)} (wide : 2562 ≤ k)
    (ok : u.Correct Good) (room : Plan.fits 1 u d) : cold k < d := by
  exact Nat.lt_of_lt_of_le ((crossover k).mpr wide) (serial (by omega) ok room)

theorem exampleCost :
    cold 4096 = 18946 ∧ 31*commands 4096 = 5022 ∧
    124*cold 4096 = 2349304 ∧ 5*4096+1 = 20481 := by
  decide +kernel

theorem warmCrossover (k : Nat) : stop k+drain < 5*k+1 ↔ 1091 ≤ k := by
  have := length k
  unfold cold boot at this
  omega

end Pinwheel.Collective.Compatibility.Final
