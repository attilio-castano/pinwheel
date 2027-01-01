import Pinwheel.Collective.SinkStart
import Pinwheel.Collective.SinkFinal

/-! Read a counter through its BUSY fall at a constant cost per remaining credit. -/
namespace Pinwheel.Collective.Sink

open Program.StreamingReady Pipeline Cycle

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor} {b : Bool}

theorem drain (on : On d h t c (n+1)) (op : c.due = 0)
    (hit : ∀ i, i ≤ n → d.matchAt h (t+i*d.stride) = true)
    (halt : p.fetch 1 = some .halt) : Last d h (t+n*d.stride) := by
  induction n generalizing c t
  · simpa using on.last (by simpa using hit 0 (Nat.le_refl _)) op halt
  · rename_i n ih
    have a := on.normal (by simpa using hit 0 (Nat.zero_le _)) op (Nat.succ_pos _)
    rw [Nat.succ_mul, Nat.add_comm (n*d.stride), ← Nat.add_assoc]
    apply ih a.1 rfl
    intro j le
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hit (j+1)
      (Nat.succ_le_succ le)

theorem read (on : On d h t c (n+1)) (op : c.due = 0)
    (hit : ∀ i, t ≤ i → i ≤ t+n*d.stride → d.matchAt h i = true)
    (halt : p.fetch 1 = some .halt) :
    let endTick := t+n*d.stride+d.hi.val+4
    (h.state endTick).phase.busy ∧ (h.state (endTick+1)).phase = .completed := by
  have res := drain on op (fun i le => hit _ (Nat.le_add_right _ _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right d.stride le) _)) halt
  exact ⟨congrArg Phase.busy res.stop, res.done⟩

end Pinwheel.Collective.Sink
