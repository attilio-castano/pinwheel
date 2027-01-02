import Pinwheel.Collective.AddressCapture

/-! No other captures. At an accepted RELEASE the host has read
exactly the selected bit, including any reads before completion. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

variable {bit high : Bool}

theorem clean (go : RequestAt high h f) (l : Ledger h) : (l.record (f+4)).captured = [] := by
  have init : (l.record (f+1)).captured = [] := by
    simp [Ledger.record,BitTrace.step,(h.runtime f).1,go.cmd,go.ok]
  have x := accepted go
  obtain ⟨ph,pc,op,one,_,room⟩ := Sensor.prepare (s := trigger high) x.cut go.word x.one x.empty
  have low := Sensor.reserve (h := h) (t := f+2) (s := trigger high) rfl rfl ph pc op one room
  rw [l.inside (t := f+3) (by simp [low.1,Phase.busy]),
    l.inside (t := f+2) (by simp [ph,Phase.busy]),
    l.inside (t := f+1) (by simp [x.cut.1,Phase.busy])]
  simp [BitTrace.clock,init,State.rxEvent,State.captures,x.cut.1,ph,low.1,low.2.2.1,
    Sensor.read,Instruction.hasHighGuard]

theorem before (go : RequestAt high h f) (hit : CaptureAt high h f t bit)
    (l : Ledger h) (lo : f+2 ≤ i) (hi : i ≤ t) : (l.record (i+2)).captured = [] := by
  induction lo
  · exact clean go l
  rename_i j lo ih
  have w := hit.run.holds _ lo (Nat.le_of_lt hi)
  have miss : (h.state (j+2)).waitReady = false := by
    rw [State.waitReady,w.2.2.1,sampling]
    exact hit.first.2.2 _ lo hi
  rw [l.inside (t := j+2) (by simp [w.1,Phase.busy])]
  simp [BitTrace.clock,ih (by omega),State.rxEvent,State.captures,w.1,miss]

theorem captured (go : RequestAt high h f) (hit : CaptureAt high h f t bit) (l : Ledger h) :
    (l.record (t+4)).captured = [bit] := by
  have w := hit.run.holds t hit.first.1 (Nat.le_refl _)
  rw [l.inside (t := t+3) (by simp [hit.run.active.1,Phase.busy]),
    l.inside (t := t+2) (by simp [w.1,Phase.busy])]
  simp only [BitTrace.clock,hit.evt,before go hit l hit.first.1 (Nat.le_refl _)]
  simp [State.rxEvent,State.captures,hit.run.active.1]

def ReadBack (h : Execution bus p) (t : Nat) (bit : Bool) :=
  ∀ (l : Ledger h) (i : Nat), t+4 < i → (h.input i).command = 4 →
    (h.state i).canRelease (h.input i) → (l.record i).exported = [bit]

theorem report (go : RequestAt high h f) (hit : CaptureAt high h f t bit) : ReadBack h t bit := by
  intro l i after cmd ok
  have closed : Alternate.Closed ⟨⟨p,h⟩,l,[]⟩ (t+4) i := ⟨after,cmd,ok⟩
  refine closed.empty.trans ?_
  have := hit.first.1
  rcases Alternate.retain l hit.run.fetch (go.stop.later (by omega)) after with ph|same
  · simp [State.canRelease,ph,Phase.retained] at ok
  exact same.2.trans (captured go hit l)

end Pinwheel.Collective.Address
