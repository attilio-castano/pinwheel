import Pinwheel.Collective.SensorWait

/-! Timed rows for one-word receiving and push-pull or passive pins.
LOW and HIGH refer to instruction phases. Their physical levels
are independently programmable. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

structure Row where
  low : Fin 256 := 0
  high : Fin 256 := 0
  base : Pins := {}
  top : Pins := {}
  receive : Bool := false

def Row.cell (r : Row) : Cell :=
  {lowPins := r.base, highPins := r.top, lowDuration := r.low,
   highDuration := r.high, receive := r.receive}

def Row.op (r : Row) : Instruction :=
  if r.receive then .stream r.cell none else .pulse r.cell

def Row.period (r : Row) := r.low.val + r.high.val + 3

structure At (s : State a) (j : BitVec 7) (n : Nat) (b : Book)
    (r : Row) (ph : Phase) (z : Pins) : Prop where
  phase : s.phase = ph
  pc : s.pc = j
  op : s.current = r.op
  remaining : s.remaining.toNat = n
  book : Holds s b
  pins : s.pins = z

structure Stage (s : State a) (j : BitVec 7) (n : Nat) (b : Book)
    (r : Row) (ph : Phase) (z : Pins) (k : Nat) : Prop extends At s j n b r ph z where
  count : s.countdown.toNat = k

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {r : Row} {ph : Phase}

theorem Cut.row (ok : Cut (h.state t) j n b) (row : p.fetch j.toNat = some r.op)
    (live : r.receive → 0 < n) :
    At (h.state (t+1)) j n b r .boundary r.base := by
  have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
  have keep := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
  have nz : r.receive → (h.state t).remaining ≠ 0#16 := by
    intro yes zero
    have len := ok.remaining
    simp [zero] at len
    exact Nat.ne_of_gt (live yes) len.symm
  refine ⟨?_,?_,?_,?_,keep,?_⟩
  all_goals cases v : r.receive
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.remaining,row,Row.op,v,Row.cell,
    Program.Streaming.Cell.basePins,nz]

theorem At.reserve (ok : At (h.state t) j n b r .boundary r.base)
    (free : r.receive → ∃ ys, b = .collecting ys) :
    Stage (h.state (t+1)) j n b r .low r.base r.low.val := by
  have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
  have keep := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
  have room : r.receive → (h.state t).rx.writable = true := by
    intro active
    obtain ⟨_,rfl⟩ := free active
    simpa [Program.Streaming.Queue.writable] using ok.book.room
  refine ⟨⟨?_,?_,?_,?_,keep,?_⟩,?_⟩
  all_goals cases v : r.receive
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.op,ok.remaining,Row.op,v,Row.cell,
    State.canReserve,State.txReady,State.rxReady,Instruction.isStream,Instruction.cell,
    Program.Streaming.Cell.dataPins,Program.Streaming.Cell.basePins,room]

theorem Stage.down (ok : Stage (h.state t) j n b r ph z (k+1))
    (side : ph = .low ∨ ph = .high) :
    Stage (h.state (t+1)) j n b r ph z k := by
  have go := h.go (t:=t) (by rw [ok.phase]; rcases side with rfl|rfl <;> rfl)
  have count := ok.count
  have nz : (h.state t).countdown ≠ 0#8 := fun eq => by simp [eq] at count
  have sub := BitVec.toNat_sub_of_le (x:=(h.state t).countdown) (y:=1#8)
    (by change 1 ≤ (h.state t).countdown.toNat; omega)
  have keep := ok.book.keep go (by rcases side with rfl|rfl <;> simp [State.timedOut,ok.phase])
    (by rcases side with rfl|rfl <;> simp [State.captures,ok.phase,nz])
  refine ⟨⟨?_,?_,?_,?_,keep,?_⟩,?_⟩
  all_goals rcases side with rfl|rfl
  all_goals simp [go,clock,engine,ok.phase,ok.pc,ok.op,ok.remaining,ok.pins,nz,sub,count]

theorem Stage.hold (ok : Stage (h.state t) j n b r ph z k)
    (side : ph = .low ∨ ph = .high) :
    Shows h z t (t+k+1) ∧ Stage (h.state (t+k)) j n b r ph z 0 := by
  induction k generalizing t
  · exact ⟨fun i lo hi => by rw [show i=t by omega]; exact ok.pins,ok⟩
  rename_i k ih
  obtain ⟨drive,last⟩ := ih (ok.down side)
  rw [show t+(k+1) = t+1+k by omega]
  refine ⟨?_,last⟩
  intro v lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|after
  · exact ok.pins
  exact drive v after hi

theorem At.low (ok : At (h.state t) j n b r .boundary r.base)
    (free : r.receive → ∃ ys, b = .collecting ys) :
    Shows h r.base t (t+1+r.low.val+1) ∧
    Stage (h.state (t+1+r.low.val)) j n b r .low r.base 0 := by
  obtain ⟨drive,last⟩ := (ok.reserve free).hold (Or.inl rfl)
  refine ⟨?_,last⟩
  intro v lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl|after
  · exact ok.pins
  exact drive v after hi

end Pinwheel.Collective.Sensor
