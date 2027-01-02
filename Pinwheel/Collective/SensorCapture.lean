import Pinwheel.Collective.SensorCell

/-! Exactly one event at the LOW to HIGH transition of an active
receive cell. A pulse leaves the book unchanged. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {r : Row} {ph : Phase}

private theorem Stage.high {v : Book} (ok : Stage (h.state t) j n b r .low r.base 0)
    (held : Holds (h.state (t+1)) v) :
    Stage (h.state (t+1)) j n v r .high r.top r.high.val := by
  have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq ok.count
  refine ⟨⟨?_,?_,?_,?_,held,?_⟩,?_⟩
  all_goals cases m : r.receive
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.op,ok.remaining,zero,Row.op,m,Row.cell,
    Instruction.hasHighGuard,Instruction.cell,Instruction.isStream,State.enterHigh,State.highPins,
    State.captureData,Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins]

theorem Stage.pulse (ok : Stage (h.state t) j n b r .low r.base 0) (off : r.receive = false) :
    Stage (h.state (t+1)) j n b r .high r.top r.high.val := by
  apply ok.high
  apply ok.book.keep (h.go (by simp [ok.phase,Phase.busy]))
  · simp [State.timedOut,ok.phase]
  simp [State.captures,ok.op,Row.op,off,Instruction.isStream]

theorem Stage.sample
    (ok : Stage (h.state t) j (n+1) (.collecting xs) r .low r.base 0)
    (on : r.receive) (room : xs.length+n < 32) (past : 2 ≤ t) :
    Stage (h.state (t+1)) j (n+1) (after n (xs ++ [raw h (t-2)])) r .high r.top r.high.val := by
  apply ok.high
  apply ok.book.save room ok.remaining (h.go (by simp [ok.phase,Phase.busy])) _ _ _ past
  · simp [State.timedOut,ok.phase]
  · have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq ok.count
    simp [State.captures,ok.phase,zero,ok.op,Row.op,on,Row.cell,Instruction.isStream,
      Instruction.cell,Instruction.hasHighGuard]
  simp [ok.op,Row.op,on,Row.cell,Instruction.cell]

theorem Stage.exit (ok : Stage (h.state t) j n b r .high r.top 0)
    (last : r.receive → n = 1) :
    Cut (h.state (t+1)) (j+1) (n-r.receive.toNat) b ∧ (h.state (t+1)).pins = r.base := by
  have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq ok.count
  have keep := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
  refine ⟨⟨?_,?_,?_,keep⟩,?_⟩
  all_goals cases m : r.receive
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.op,ok.remaining,zero,Row.op,m,Row.cell,
    Instruction.cell,Instruction.isStream,Program.Streaming.Cell.basePins]
  all_goals simp [last m]

theorem Stage.repeat (ok : Stage (h.state t) j (n+2) b r .high r.top 0) (on : r.receive) :
    At (h.state (t+1)) j (n+1) b r .boundary r.base := by
  have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
  have zero : (h.state t).countdown = 0 := BitVec.eq_of_toNat_eq ok.count
  have keep := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
  have sub := BitVec.toNat_sub_of_le (x:=(h.state t).remaining) (y:=1#16)
    (by change 1 ≤ (h.state t).remaining.toNat; rw [ok.remaining]; omega)
  refine ⟨?_,?_,?_,?_,keep,?_⟩
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.op,ok.remaining,zero,Row.op,on,Row.cell,
    Instruction.cell,Instruction.isStream,Program.Streaming.Cell.basePins,sub]

end Pinwheel.Collective.Sensor
