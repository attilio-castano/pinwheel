import Pinwheel.Collective.Pipeline

/-! An installed program with one open receive word. During the run
the host neither pops RX nor releases the transfer. All clock and
sampler laws come from the ordinary Ready execution. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

structure Device (a : Nat) (p : Program) extends Execution a p where
  quiet : ∀ t, (input t).rxPop = false
  retain : ∀ t, (input t).command ≠ 4

def raw (h : Device a p) (t : Nat) := (h.input t).rawInputs[0]

inductive Book
  | collecting (bits : List Bool)
  | queued (bits : List Bool)

def Holds (s : State a) : Book → Prop
  | .collecting xs => s.pendingRx = xs ∧ s.rx.Contents []
  | .queued xs => s.pendingRx = [] ∧ ∃ c, s.rx.Contents [c] ∧ c.rxBits = xs

def after (n : Nat) (xs : List Bool) :=
  if n = 0 then Book.queued xs else Book.collecting xs

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins}

theorem Holds.room (e : Holds s (.collecting xs)) :
    s.rx.count.val < Program.Streaming.queueDepth a := by
  rw [← e.2.length]
  exact Program.Streaming.queueDepth_positive _

theorem Holds.used (e : Holds s (.collecting xs)) :
    s.rxUsed.toNat = xs.length := by
  simpa [State.pendingRx] using congrArg List.length e.1

theorem Holds.same (ok : Holds s b) {r : State a}
    (partialEq : r.pendingRx = s.pendingRx) (queue : r.rx = s.rx) : Holds r b := by
  cases b <;> simp only [Holds, partialEq, queue] <;> exact ok

theorem Holds.keep (ok : Holds (h.state t) b)
    (go : h.state (t+1) = clock p (h.input t) (h.state t))
    (safe : (h.state t).timedOut = false) (off : (h.state t).captures = false) :
    Holds (h.state (t+1)) b := by
  apply ok.same
  · obtain ⟨w,k,_⟩ := engine_rx_fields p (h.state t)
    simp [State.pendingRx, go, clock, w, k, safe, off]
  have idle : (h.state t).hostPop (h.input t) = false := by simp [State.hostPop, h.quiet]
  have empty : (h.state t).enginePush = none := by simp [State.enginePush, State.emittingCapture, safe, off]
  rw [go]
  simp only [clock, idle, empty]
  rfl

theorem Device.go (h : Device a p) (on : (h.state t).phase.busy) :
    h.state (t+1) = clock p (h.input t) (h.state t) := by
  exact ticking h.toExecution on

theorem Holds.save (ok : Holds (h.state t) (.collecting xs))
    (room : xs.length+n < 32) (rem : (h.state t).remaining.toNat = n+1)
    (go : h.state (t+1) = clock p (h.input t) (h.state t))
    (safe : (h.state t).timedOut = false) (on : (h.state t).captures = true)
    (first : (h.state t).current.cell.rxInput = 0) (past : 2 ≤ t) :
    Holds (h.state (t+1)) (after n (xs ++ [raw h (t-2)])) := by
  have used := ok.used
  have flow := engine_rx_flow p (h.state t) (by omega)
  have sample : (h.state t).samplerSecond = (h.input (t-2)).rawInputs := by
    simpa [Nat.sub_add_cancel past] using sampling h.toExecution (t-2)
  have event : (h.state t).rxEvent = [raw h (t-2)] := by simp [State.rxEvent, on, sample, first, raw]
  have idle : (h.state t).hostPop (h.input t) = false := by simp [State.hostPop, h.quiet]
  rw [ok.1,event] at flow
  rw [go]
  cases n
  · have last : (h.state t).remaining = 1 := BitVec.eq_of_toNat_eq rem
    have send : (h.state t).emittingCapture = true := by simp [State.emittingCapture, on, last]
    obtain ⟨c,pc⟩ : ∃ c, (h.state t).enginePush = some c := by simp [State.enginePush, safe, send]
    have done : (engine p (h.state t)).pendingRx = [] := by
      simp [State.pendingRx, (engine_rx_fields p _).2.1, safe, on, send]
    simp [pc,done] at flow
    refine ⟨done,c,?_,flow.symm⟩
    simp only [clock, pc, idle]
    exact ok.2.push _ _ c ok.room
  rename_i n
  have skip : (h.state t).rxUsed ≠ 31#6 := by
    intro eq
    simp [eq] at used
    omega
  have stay : (h.state t).remaining ≠ 1#16 := by
    intro eq
    simp [eq] at rem
  have none : (h.state t).enginePush = .none := by
    simp [State.enginePush, State.emittingCapture, safe, skip, stay]
  simp [none] at flow
  refine ⟨flow.symm,?_⟩
  simp only [clock, idle, none]
  exact ok.2

end Pinwheel.Collective.Sensor
