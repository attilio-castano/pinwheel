import Pinwheel.Collective.SevenLatency

/-! RX contents are invisible to future control after
START with no host service. Keep counts, offsets and the entire
rest of the machine, including TX. Observe a sample only through
the guard test for control and the data bit for the receive path. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def paint (q : Queue a) : Queue a :=
  {q with memory := (Program.Streaming.Queue.empty a).memory}

def blank (s : State a) : State a :=
  {s with rxPartial := 0, rx := paint s.rx}

def gate (s : State a) (x : BitVec 2) := (fill s 0 x).captures

def test (s : State a) (x : BitVec 2) := (fill s 0 x).waitReady

def Seen (s : State a) (x y : BitVec 2) :=
  s.phase = .waiting → test s x = test s y

variable (p s x y)

theorem simpleTick :
    tick p s x = latch (fill s 0 x) 0 0 (fill (engine p (fill s 0 x)) 0 0) := by
  exact idle_eq ..

theorem paint_tick (q r : Queue a) (m n : Option Chunk)
    (same : paint q = paint r) (emit : m.isSome = n.isSome) :
    paint (q.tick m false) = paint (r.tick n false) := by
  cases q
  cases r
  simp [paint] at same
  simp [paint,Program.Streaming.Queue.tick,Program.Streaming.Queue.willPush,
    Program.Streaming.Queue.willPop,Program.Streaming.Queue.writable,emit,same]

theorem latch_data (e : State a) :
    blank (latch s x y e) =
      {blank e with
        tx := (blank s).tx.tick none (blank s).enginePop,
        rx := paint (s.rx.tick s.enginePush false), txAccepted := s.txAccepted,
        rxPopped := s.rxPopped, samplerFirst := x, samplerSecond := y} := by
  rfl

theorem issue : (blank s).enginePush.isSome = s.enginePush.isSome := by
  simp only [State.enginePush,State.timeoutChunk]
  simp only [apply_ite Option.isSome]
  rfl

theorem engine_blank :
    blank (engine p (blank s)) = blank (engine p s) := by
  have go : (blank s).canReserve = s.canReserve := rfl
  have ready : (blank s).waitReady = s.waitReady := rfl
  simp only [engine,go,ready, show (blank s).phase = s.phase from rfl,
    show (blank s).pc = s.pc from rfl, show (blank s).current = s.current from rfl,
    show (blank s).countdown = s.countdown from rfl,
    show (blank s).remaining = s.remaining from rfl]
  cases s.phase <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

theorem tick_blank : blank (tick p (blank s) x) = blank (tick p s x) := by
  rw [simpleTick,simpleTick,latch_data,latch_data]
  have eq := engine_blank p (fill s 0 x)
  have mem := paint_tick (paint s.rx) s.rx (blank (fill s 0 x)).enginePush
    (fill s 0 x).enginePush rfl (issue _)
  rw [show fill (blank s) 0 x = blank (fill s 0 x) from rfl]
  simp only [show ∀ r : State a, blank (fill r 0 0) = fill (blank r) 0 0 from fun _ => rfl,
    eq,show (blank (fill s 0 x)).rx = paint s.rx from rfl,mem]
  rfl

end Pinwheel.Collective.Seven.Machine
