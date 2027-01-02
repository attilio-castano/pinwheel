import Pinwheel.Collective.Network
import Pinwheel.Program.StreamingReadyLoader

/-! Common-edge evaluation for four public quad ports. All four sets
of raw samples use the drives from the same pre-edge state. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

inductive Port where
  | left | right | flag | gate
  deriving DecidableEq, Repr

structure Four (α : Type) where
  left : α
  right : α
  flag : α
  gate : α

def Four.get (q : Four α) : Port → α
  | .left => q.left
  | .right => q.right
  | .flag => q.flag
  | .gate => q.gate

def four (f : Port → α) : Four α := ⟨f .left, f .right, f .flag, f .gate⟩

@[simp] theorem get_four (f : Port → α) (p : Port) : (four f).get p = f p := by
  cases p <;> rfl

def all (f : Port → Bool) := f .left && f .right && f .flag && f .gate

theorem each {f : Port → Bool} (checked : all f = true) (p : Port) : f p = true := by
  simp only [all, Bool.and_eq_true] at checked
  cases p <;> simp [checked]

structure Device where
  ops : List Instruction
  idle : Pins
  image : Compiled ops idle

def device (lt eq : Bool) : Port → Device
  | .left | .right => ⟨_, _, sender lt eq⟩
  | .flag => ⟨_, _, latch⟩
  | .gate => ⟨_, _, detector⟩

def program (lt eq : Bool) (p : Port) := (device lt eq p).image.program

def upload (dev : Device) := BootPins.compiled dev.image 0

abbrev Sample := Four Session.Pins
abbrev States := Four (Session.State 1)

def initial (lt eq : Bool) : States := four fun p => Loader.seed (upload (device lt eq p))

def connect (out : Port → Pins) (host : Sample) : Sample :=
  let go := BitVec.ofNat 2 (if (out .gate).enabled[0] then 0 else 1)
  let xy := nets (out .left) (out .right) (out .flag)
  let value := BitVec.ofBool xy.2 ++ BitVec.ofBool xy.1
  four fun p => {host.get p with rawInputs := match p with
    | .left | .right => go
    | .flag | .gate => value}

def supplied (s : States) (host : Sample) : Sample :=
  connect (fun p => (s.get p).core.pins) host

def advance (lt eq : Bool) (s : States) (host : Sample) : States :=
  let io := supplied s host
  four fun p => (s.get p).step (program lt eq p) false (io.get p)

def valid (s : States) (host : Sample) : Bool :=
  let io := supplied s host
  all fun p =>
    let i := ((s.get p).command (io.get p)).runtime
    !i.initialize && i.command != 15 && i.command != 1 && i.command != 2

def run (lt eq : Bool) (s : States) (stimuli : List Sample) :=
  stimuli.foldl (advance lt eq) s

def pin (host : List Sample) := host.headD (four fun _ => {})

def quiet (s : States) : Bool :=
  all fun p => (s.get p).host.phase == 0 && !(s.get p).host.active

def clearStart (s : States) (host : Sample) : Bool :=
  (s.flag.command (supplied s host).flag).runtime.command != 3

/-- Before GO allow START on C. From GO on, check that no restart occurs. -/
def scan (lt eq running : Bool) (s : States) : List Sample → States × Bool
  | [] => (s, true)
  | h :: hs =>
    let next := scan lt eq running (advance lt eq s h) hs
    (next.1, valid s h && (!running || clearStart s h) && next.2)

variable {lt eq running : Bool} {s : States} {hs : List Sample} {h : Sample}

theorem scan_run (lt eq running : Bool) (s : States) (hs : List Sample) :
    (scan lt eq running s hs).1 = run lt eq s hs := by
  induction hs generalizing s
  · rfl
  rename_i h hs ih
  exact ih _

theorem legitimate (ok : valid s h) (p : Port) :
    Session.RuntimeInput (s.get p) ((supplied s h).get p) := by
  unfold valid at ok
  have parts := each ok p
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at parts
  exact ⟨parts.1.1.1, parts.1.1.2, parts.1.2, parts.2⟩

private theorem quietInput (q : quiet s) (p : Port) :
    let i := (supplied s (pin [])).get p
    i.initialize = false ∧ i.csn = true ∧
    ((s.get p).command i).runtime.command = 0 ∧
    (s.get p).host.phase = 0 ∧ (s.get p).host.active = false := by
  unfold quiet at q
  have parts := each q p
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at parts
  simp [supplied, connect, pin, Session.State.command, Program.Streaming.Host.State.command,
    Program.Streaming.Host.State.delivering, parts]

private theorem checkAll {f : Port → Bool} (checks : ∀ p, f p = true) : all f = true := by
  simp [all, checks]

theorem after (q : quiet s) (lt eq : Bool) :
    valid s (pin []) ∧ clearStart s (pin []) ∧ quiet (advance lt eq s (pin [])) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold valid
    apply checkAll
    intro p
    have facts := quietInput q p
    have reset : ((s.get p).command ((supplied s (pin [])).get p)).runtime.initialize =
      false := facts.1
    simp [facts.2.2.1, reset]
  · have cmd := (quietInput q .flag).2.2.1
    change (s.flag.command (supplied s (pin [])).flag).runtime.command = 0 at cmd
    simp [clearStart, cmd]
  · unfold quiet
    apply checkAll
    intro p
    obtain ⟨init, cs, _, ph, inactive⟩ := quietInput q p
    simp [advance, Session.State.step, Session.State.hostInput, Session.Pins.host,
      Program.Streaming.Session.Pins.host,
      Program.Streaming.Host.step, Program.Streaming.Host.State.closingRequest,
      Program.Streaming.Host.State.startingFrame, Program.Streaming.Host.State.closing,
      Program.Streaming.Host.State.finishingCRC, init, cs, ph, inactive]

def trace (lt eq : Bool) (s : States) (hs : List Sample) : Nat → States
  | 0 => s
  | j+1 => advance lt eq (trace lt eq s hs j) (pin (hs.drop j))

def Admitted (lt eq : Bool) (s : States) (hs : List Sample) : Prop :=
  (scan lt eq true s hs).2 ∧ quiet (run lt eq s hs)

theorem firstOK (ok : Admitted lt eq s hs) :
    valid s (pin hs) ∧ clearStart s (pin hs) ∧
    Admitted lt eq (advance lt eq s (pin hs)) (hs.drop 1) := by
  obtain ⟨good, rest⟩ := ok
  cases hs
  · obtain ⟨v, k, next⟩ := after rest lt eq
    exact ⟨v, k, rfl, next⟩
  · simp only [scan, Bool.and_eq_true, Bool.not_true, Bool.false_or] at good
    exact ⟨good.1.1, good.1.2, good.2, rest⟩

theorem remainder (ok : Admitted lt eq s hs) (j : Nat) :
    Admitted lt eq (trace lt eq s hs j) (hs.drop j) := by
  induction j
  · exact ok
  rename_i j ih
  rw [trace, ← List.drop_drop]
  exact (firstOK ih).2.2

theorem prefix_eq (lt eq : Bool) (s : States) (hs : List Sample) {j : Nat} (h : j ≤ hs.length) :
    trace lt eq s hs j = run lt eq s (hs.take j) := by
  induction j
  · rfl
  rename_i j ih
  rw [trace, ih (by omega), List.take_succ_eq_append_getElem h]
  have atJ : pin (hs.drop j) = hs[j] := by
    rw [List.drop_eq_getElem_cons h]
    rfl
  rw [atJ, run, run, List.foldl_append]
  rfl

def history (ok : Admitted lt eq s hs) (p : Port) : Execution 1 (program lt eq p) := by
  refine {
    input := fun j =>
      let q := trace lt eq s hs j
      ((q.get p).command ((supplied q (pin (hs.drop j))).get p)).runtime
    state := fun j => ((trace lt eq s hs j).get p).core
    runtime := ?_
    transition := ?_ }
  · intro j
    have okAt := legitimate (firstOK (remainder ok j)).1 p
    exact ⟨okAt.1, okAt.2.1⟩
  · intro j
    simp [trace, advance, Session.State.step]

private theorem raw_pair : ∀ a b : Bool,
    (((BitVec.ofBool b ++ BitVec.ofBool a)[0]), (BitVec.ofBool b ++ BitVec.ofBool a)[1]) =
      (a, b) := by
  decide +kernel

theorem wired (ok : Admitted lt eq s hs) :
    Wired (lt := lt) (eq := eq) (history ok .left) (history ok .right)
      (history ok .flag) (history ok .gate) := by
  have go : ∀ b : Bool, (BitVec.ofNat 2 (if b then 0 else 1))[0] = (!b) := by decide +kernel
  refine ⟨go _, go _, fun j => ?_, fun _ => rfl⟩
  let q := trace lt eq s hs j
  let xy := nets q.left.core.pins q.right.core.pins q.flag.core.pins
  exact raw_pair xy.1 xy.2

theorem noRestart (ok : Admitted lt eq s hs) (m : Nat) :
    NoRestart (history ok .flag) m := by
  intro j _
  have good := (firstOK (remainder ok j)).2.1
  exact bne_iff_ne.mp good

end Board
end Pinwheel.Collective.Comparison
