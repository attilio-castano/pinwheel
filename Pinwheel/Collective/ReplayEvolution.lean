import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Collective.Pipeline

/-! Close a causal board for any duration even when no predicted
trace is supplied. Approximation n starts afresh at time zero and
unrolls at most n transitions. No state at t depends on the arbitrary
tail after t. -/
namespace Pinwheel.Collective.Replay

open Program.StreamingReady

namespace Board
variable {I : Type} (c : Board I)

def stage : Nat → Timeline I (State 1)
  | 0 => fun i _ => c.initial i
  | n+1 => fun i t =>
    match t with
    | 0 => c.initial i
    | t+1 => c.advance i t (c.connect (drives (stage n)) i t) (stage n i t)

def evolve (i : I) (t : Nat) := c.stage t i t

theorem stable (t n m : Nat) (i : I) (a : t ≤ n) (b : t ≤ m) : c.stage n i t = c.stage m i t := by
  induction t using Nat.strongRecOn generalizing n m i
  rename_i t ih
  cases t
  · cases n <;> cases m <;> rfl
  rename_i t
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have pre : Through t (c.stage n) (c.stage m) := fun j u le => ih u (by omega) _ _ j (by omega) (by omega)
  have pads : Through t (drives (c.stage n)) (drives (c.stage m)) :=
    fun j u le => congrArg State.pins (pre j u le)
  simp only [stage,c.causal _ _ _ pads,pre i t (Nat.le_refl _)]

theorem actual (k : Nat) : c.Run k c.evolve := by
  refine ⟨fun _ => rfl,?_⟩
  intro i t _
  have pads : Through t (drives (c.stage t)) (drives c.evolve) :=
    fun j u le => congrArg State.pins (c.stable u t u j le (Nat.le_refl _))
  change c.advance i t (c.connect (drives (c.stage t)) i t) (c.evolve i t) = _
  rw [c.causal _ _ _ pads]

theorem determined {k x} (h : c.Run k x) : Through k x c.evolve := by
  exact c.unique h (c.actual k)

/-- Project the unique feedback run to an ordinary single-chip execution. -/
def device (ok : ∀ i t, (c.host i t).Runtime) (i : I) : Pipeline.Execution 1 (c.image i) where
  input t := {c.host i t with rawInputs := c.connect (drives c.evolve) i t}
  state := c.evolve i
  runtime t := ok i t
  transition t := (c.actual (t+1)).next i t (Nat.lt_succ_self _)

end Board

end Pinwheel.Collective.Replay
