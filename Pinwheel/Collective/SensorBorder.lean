import Pinwheel.Collective.SensorQueue

/-! Contracts at program boundaries. The store includes all RX bits
and pin intervals are half-open in pre-edge time. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

structure Cut (s : State a) (j : BitVec 7) (n : Nat) (b : Book) : Prop where
  phase : s.phase = .fetch
  pc : s.pc = j
  remaining : s.remaining.toNat = n
  book : Holds s b

def Shows (h : Device a p) (z : Pins) (t u : Nat) :=
  ∀ i, t ≤ i → i < u → (h.state i).pins = z

structure Start (h : Device a p) (f n : Nat) : Prop where
  command : (h.input f).command = 3
  count : (h.input f).startCount.toNat = n
  permit : (h.state f).canStart (h.input f)

structure Result (h : Device a p) (t : Nat) (xs : List Bool) : Prop where
  completed : ∀ i ≥ t, (h.state i).phase = .completed
  saved : ∀ i ≥ t, Holds (h.state i) (.queued xs)
  idle : ∀ i ≥ t, (h.state i).pins = p.idle

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins}

theorem Start.fetch (ok : Start h t n) :
    Cut (h.state (t+1)) 0 n (.collecting []) ∧ (h.state (t+1)).pins = p.idle := by
  rw [h.transition]
  simp [step,(h.runtime t).1,ok.command,ok.permit,State.start]
  exact ⟨rfl,rfl,ok.count,rfl,Program.Streaming.Queue.empty_contents _⟩

theorem Device.finished (h : Device a p) (done : (h.state t).phase = .completed) :
    h.state (t+1) = clock p (h.input t) (h.state t) := by
  have shut := h.retain t
  change (h.input t).command ≠ 4#4 at shut
  rw [h.transition]
  have warm : (h.input t).command ≠ 15#4 := (h.runtime t).2
  simp [step,(h.runtime t).1,warm,shut,State.canStart,done]

theorem Cut.halt (ok : Cut (h.state t) j 0 (.queued xs))
    (row : p.fetch j.toNat = some .halt) : Result h (t+1) xs := by
  have end0 : ∀ i ≥ t+1, (h.state i).phase = .completed ∧
      Holds (h.state i) (.queued xs) ∧ (h.state i).pins = p.idle := by
    intro i hi
    induction hi
    · have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
      have stable := ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase])
      refine ⟨?_,stable,?_⟩
      all_goals simp [go,clock,engine,ok.phase,ok.pc,row,State.stop]
    rename_i u _ ih
    obtain ⟨done,book,pins⟩ := ih
    have go := h.finished done
    have stable := book.keep go (by simp [State.timedOut,done]) (by simp [State.captures,done])
    refine ⟨?_,stable,?_⟩
    all_goals simp [go,clock,engine,done,pins]
  exact ⟨fun i hi => (end0 i hi).1,fun i hi => (end0 i hi).2.1,fun i hi => (end0 i hi).2.2⟩

theorem Shows.join (left : Shows h z t u) (right : Shows h z u k) :
    Shows h z t k := by
  intro v lo hi
  by_cases before : v < u
  · exact left v lo before
  exact right v (by omega) hi

theorem Shows.last (left : Shows h z t u) (right : (h.state u).pins = z) :
    Shows h z t (u+1) := by
  intro v lo hi
  by_cases before : v < u
  · exact left v lo before
  rwa [show v = u by omega]

end Pinwheel.Collective.Sensor
