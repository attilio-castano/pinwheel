import Pinwheel.Collective.SevenNetwork

/-! Close the loop on two ideal wires, indexed from START.
The only external signals after launch are the faulty driver's actions. -/
namespace Pinwheel.Collective.Seven

open Program.StreamingReady Pipeline

structure Election where
  proposal : Participant → Bool
  fault : Option Participant
  action : Nat → Bool
  probe : Participant → Bool := fun _ => false
  extra : Fin 256 := 7

namespace Election

variable (e : Election)

def ballot (i : Participant) : Ballot :=
  ⟨e.proposal i, e.probe i, e.extra⟩

def anyOn (drive : Participant → Bool) (s : Side) :=
  (List.finRange 7).any fun i => bank i == s && drive i

def lineBits (drive : Participant → Bool) :=
  pair (anyOn drive false) (anyOn drive true)

abbrev Network := Participant → State 1

def drive (t : Nat) (z : Network) (i : Participant) : Bool :=
  if failed e.fault i then e.action t else (z i).pins.enabled[0]

def input (t : Nat) (z : Network) : Input :=
  { command := if t = 0 then 3 else 0
    startCount := 1
    expectedGeneration := 1
    rawInputs := lineBits (e.drive t z) }

/-- Advance every chip from the same pre-edge snapshot. The
unused state of a faulty chip cannot affect any of the pins. -/
def states : Nat → Network
  | 0 => fun _ => {generation := 1}
  | t+1 => fun i => step (image (e.ballot i).row) (e.input t (states t)) (states t i)

theorem simple (t : Nat) : (e.input t (e.states t)).Runtime := by
  by_cases h : t = 0 <;> simp [Program.Streaming.Input.Runtime, input, h]

theorem bits (drive : Participant → Bool) :
    Sample bank drive (lineBits drive) := by
  refine ⟨anyOn drive false, anyOn drive true, ?_, ?_, rfl⟩
  all_goals simp [anyOn, line, List.mem_finRange]

def device (i : Participant) : Device 1 (e.ballot i) where
  input t := e.input t (e.states t)
  state t := e.states t i
  runtime := e.simple
  transition _ := rfl

def circuit : Round 1 bank (failed e.fault) e.proposal where
  extra := e.extra
  probe := e.probe
  chip i _ := e.device i
  hostile _ t := e.action t
  delay _ _ := 0

theorem bus (i : Participant) (t : Nat) :
    Sample bank (e.circuit.tap i t) ((e.device i).input t).rawInputs := by
  have eq : e.circuit.tap i t = e.drive t (e.states t) := by
    funext j
    cases h : failed e.fault j <;> simp [Round.tap, circuit, drive, h, device]
  rw [eq]
  exact bits _

theorem wired : e.circuit.Wired 0 := by
  constructor
  · intro i _
    constructor <;> rfl
  · exact fun _ _ _ _ => Nat.zero_le _
  exact fun i _ => e.bus i _

theorem quiet (i : Participant) (lo hi : Nat) :
    NoRelease (e.device i) lo hi := by
  intro j _ _
  by_cases h : j = 0 <;> simp [device, input, h]

/-- No wiring, start, termination or service hypotheses. The adversary
supplies a whole stream of actions. Exactly one entry can matter. -/
theorem solve :
    ∃ d, (d = true ↔ Both bank (fun i =>
        if failed e.fault i then e.action (2+e.extra.val) else e.proposal i)) ∧
      Valid (failed e.fault) e.proposal d ∧
      ∀ i, failed e.fault i = false → ∀ t, e.extra.val+7 ≤ t → Local (e.states t i) d := by
  obtain ⟨d, pred, valid, _, stored⟩ :=
    Round.survive e.wired (fun i _ => e.quiet i _ _)
  refine ⟨d, pred, valid, ?_⟩
  intro i hi t late
  have le : e.circuit.sample 0 + 5 ≤ t := by simp [Round.sample, circuit]; omega
  exact (stored i hi t le (e.quiet i _ _)).1

end Election

end Pinwheel.Collective.Seven
