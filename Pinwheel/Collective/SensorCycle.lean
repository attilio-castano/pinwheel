import Pinwheel.Collective.SensorCapture

/-! The observable phases of one row. A full period includes the
boundary clock and omits the following fetch. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

def Cycle (h : Device a p) (r : Row) (t : Nat) :=
  Shows h r.base t (t+r.low.val+2) ∧ Shows h r.top (t+r.low.val+2) (t+r.period)

def picked (h : Device a p) (r : Row) (t : Nat) := raw h (t+r.low.val-1)

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {r : Row}

theorem At.cycle (ok : At (h.state t) j (n+1) (.collecting xs) r .boundary r.base)
    (on : r.receive) (room : xs.length+n < 32) (past : 1 ≤ t) :
    Cycle h r t ∧ Stage (h.state (t+r.period-1)) j (n+1)
      (after n (xs ++ [picked h r t])) r .high r.top 0 := by
  obtain ⟨lo,bot⟩ := ok.low (fun _ => ⟨xs,rfl⟩)
  obtain ⟨hi,last⟩ := (bot.sample on room (by omega)).hold (Or.inr rfl)
  have x : t+1+r.low.val+1 = t+r.low.val+2 := by omega
  have y : t+r.low.val+2+r.high.val+1 = t+r.period := by unfold Row.period; omega
  rw [x] at lo hi last
  rw [y] at hi
  rw [show t+1+r.low.val-2=t+r.low.val-1 by omega] at last
  rw [← y, Nat.add_sub_cancel]
  exact ⟨⟨lo,hi⟩,last⟩

theorem Cut.pulse (ok : Cut (h.state t) j n b) (row : p.fetch j.toNat = some r.op)
    (off : r.receive = false) :
    Cycle h r (t+1) ∧ Cut (h.state (t+1+r.period)) (j+1) n b ∧
      (h.state (t+1+r.period)).pins = r.base := by
  obtain ⟨lo,base⟩ := (ok.row row (by simp [off])).low (by simp [off])
  obtain ⟨hi,last⟩ := (base.pulse off).hold (Or.inr rfl)
  obtain ⟨cut,pins⟩ := last.exit (by simp [off])
  have x : t+1+1+r.low.val+1 = t+1+r.low.val+2 := by omega
  have y : t+1+r.low.val+2+r.high.val+1 = t+1+r.period := by unfold Row.period; omega
  rw [x] at lo hi cut pins
  rw [y] at hi cut pins
  simp only [off,Bool.toNat_false,Nat.sub_zero] at cut
  exact ⟨⟨lo,hi⟩,cut,pins⟩

def values (h : Device a p) (r : Row) (t n : Nat) :=
  (List.range n).map (fun i => picked h r (t+r.period*i))

structure Train (h : Device a p) (r : Row) (j : BitVec 7) (t n : Nat)
    (xs : List Bool) : Prop where
  cells : ∀ i < n, Cycle h r (t+r.period*i)
  cut : Cut (h.state (t+r.period*n)) (j+1) 0 (.queued (xs ++ values h r t n))
  pins : (h.state (t+r.period*n)).pins = r.base

theorem values_cons (h : Device a p) (r : Row) (t n : Nat) :
    values h r t (n+1) = picked h r t :: values h r (t+r.period) n := by
  simp [values,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.mul_succ,
    Nat.add_assoc,Nat.add_comm]

end Pinwheel.Collective.Sensor
