import Pinwheel.Collective.Schedule

/-! Check a cold comparison script. The checker inspects the concrete
queue contents and requests at GO. No data wave or detector timing is
part of the launch certificate. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

def prepared (s : State 1) (bits : List Bool) : Bool :=
  s.phase == .waiting && s.pc == 0 && s.current == launch && s.pins == sink 7 &&
  s.remaining.toNat == bits.length && s.txAccepted == s.total && s.rxUsed == 0 &&
  s.txValid == 0 && s.tx.count.val == 1 && s.tx.head.val == 0 && s.tx.tail.val == 1 &&
  s.tx.peek.txBits == bits

def guards (c d : State 1) : Bool :=
  c.phase == .waiting && c.pc == 0 && c.current == flag && c.remaining == 1 && c.pins == sink 0 &&
  d.phase == .waiting && d.pc == 0 && d.current == gate && d.remaining == 1 &&
  d.rxUsed == 0 && d.rxPartial == 0 && d.rx == Program.Streaming.Queue.empty 1

def hold (s : States) : Bool :=
  s.left.core.pins == sink 7 && s.right.core.pins == sink 7 && s.flag.core.pins == sink 0

def armCheck (lt eq : Bool) (x y : BitVec 8) (s : States) (hs : List Sample) : Bool :=
  let u := trace lt eq s hs 1
  let v := trace lt eq s hs 2
  s.gate.core.pins == sink 1 && hold s && hold u &&
    prepared v.left.core (byte x) && prepared v.right.core (byte y) &&
    guards v.flag.core v.gate.core

def installed (dev : Device) : Bool :=
  let pins := upload dev
  (pins.all fun p => p.rawInputs == 0) &&
  Program.Streaming.BootPins.check dev.image.words dev.idle BootPins.initialControl 0 false pins

def check (lt eq : Bool) (x y : BitVec 8) : Bool :=
  let first := scan lt eq false (initial lt eq) (before x y)
  let second := scan lt eq true first.1 (afterGO x y)
  (all fun p => installed (device lt eq p)) && first.2 && second.2 &&
  quiet second.1 && (all fun p => silent (second.1.get p)) &&
  armCheck lt eq x y first.1 (afterGO x y) &&
  received lt eq first.1 x y == reply (compareBits lt eq (byte x) (byte y))

variable {lt eq : Bool} {s : States} {hs : List Sample} {x y : BitVec 8}

private theorem single {q : Queue 1} (one : q.count.val = 1)
    (head : q.head.val = 0) (tail : q.tail.val = 1) :
    q.Contents [q.peek] := by
  constructor
  · simp [one]
  · rw [tail, head, one]
    rfl
  · intro k h
    have zero : k = 0 := by simp at h; omega
    subst k
    simp [Program.Streaming.Queue.peek, head]

private theorem payloadOK {s : State 1} {xs : List Bool} (ok : prepared s xs) :
    s.phase = .waiting ∧ s.pc = 0 ∧ s.current = launch ∧ s.pins = sink 7 ∧
    s.remaining.toNat = xs.length ∧ Loaded s xs := by
  simp only [prepared, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
  obtain ⟨ph, pc, op, pins, len, full, used, fresh, one, head, tail, data⟩ := ok
  refine ⟨ph, pc, op, pins, len, ?_, full, [s.tx.peek], single one head tail, ?_⟩
  · constructor
    · simp [full]
    · simp [fresh]
    · simp [used]
    · simp [State.ReservationCredit, op, launch, Instruction.isStream]
    · simp [State.PartialCredit, used]
  · simp [State.pendingTx, fresh, data]

private theorem detectorsOK {c d : State 1} (ok : guards c d) : Watching c ∧ Listening d := by
  simp only [guards, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
  obtain ⟨a, b, c₀, m, p, u, v, d₀, n, f, g, e⟩ := ok
  refine ⟨⟨a, b, c₀, m, p⟩, u, v, d₀, n, f, g, ?_⟩
  rw [e]
  exact Program.Streaming.Queue.empty_contents 1

theorem armed (ok : Admitted lt eq s hs) (checked : armCheck lt eq x y s hs) :
    Ready (lt := lt) (eq := eq) (history ok .left) (history ok .right)
      (history ok .flag) (history ok .gate) (byte x) (byte y) := by
  simp only [armCheck, hold, Bool.and_eq_true, beq_iff_eq, and_assoc] at checked
  obtain ⟨go, a, b, c, a', b', c', left, right, pair⟩ := checked
  obtain ⟨cx, dy⟩ := detectorsOK pair
  exact ⟨⟨⟨a, a', trivial⟩, payloadOK left⟩, ⟨⟨b, b', trivial⟩, payloadOK right⟩,
    ⟨⟨c, c', trivial⟩, cx⟩, ⟨go, dy⟩, noRestart ok _⟩

structure Checked (lt eq : Bool) (x y : BitVec 8) : Prop where
  boot : ∀ p, installed (device lt eq p)
  pre : (scan lt eq false (initial lt eq) (before x y)).2
  post : Admitted lt eq (launchState lt eq x y) (afterGO x y)
  released : ∀ p, silent ((run lt eq (launchState lt eq x y) (afterGO x y)).get p)
  armedAtGO : armCheck lt eq x y (launchState lt eq x y) (afterGO x y)
  response : received lt eq (launchState lt eq x y) x y =
    reply (compareBits lt eq (byte x) (byte y))

theorem checked (good : check lt eq x y) : Checked lt eq x y := by
  simp only [check, Bool.and_eq_true, scan_run, beq_iff_eq, and_assoc] at good
  obtain ⟨booted, pre, post, rest, free, ready, out⟩ := good
  exact ⟨each booted, pre, ⟨post, rest⟩, each free, ready, out⟩

theorem operated (v : Checked lt eq x y) :
    ∃ c d, Responds (message lt eq (byte x) (byte y)) c d ∧
      Finished (lt := lt) (eq := eq) (history v.post .left) (history v.post .right)
        (history v.post .flag) (history v.post .gate) (byte x) (byte y) c d := by
  exact network (by simp [byte]) (by simp [byte]) (wired v.post) (armed v.post v.armedAtGO)

end Board
end Pinwheel.Collective.Comparison
