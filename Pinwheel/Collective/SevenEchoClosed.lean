import Pinwheel.Collective.SevenEchoGroup
import Pinwheel.Collective.SevenClosed

/-! Run all seven equal programs on their own feedback.
The honest wires are ideal. Only the first observation has to
be the same for all the participants. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady Pipeline

structure Trial where
  proposal : Participant → Bool
  fault : Option Participant
  atFirst : Bool
  otherwiseSeen : Participant → Nat → Bool
  k : Fin 256 := 7

namespace Trial

variable (e : Trial)

/-- Only at the first contact do we insist on a common observation
of the faulty driver's contribution. Everywhere else let the fault
look different at every input. -/
def action (i : Participant) (t : Nat) :=
  if t = Group.first e.k 0 then e.atFirst else e.otherwiseSeen i t

def send (i : Participant) (t : Nat) (z : Election.Network) (j : Participant) : Bool :=
  if failed e.fault j then e.action i t else (z j).pins.enabled[0]

def input (i : Participant) (t : Nat) (z : Election.Network) : Input :=
  { command := if t = 0 then 3 else 0
    startCount := (choice (e.proposal i)).left
    expectedGeneration := 1
    rawInputs := Election.lineBits (e.send i t z) }

def states : Nat → Election.Network
  | 0 => fun _ => {generation := 1}
  | t+1 => fun i => step (code e.k) (e.input i t (states t)) (states t i)

def device (i : Participant) : Run 1 e.k where
  input t := e.input i t (e.states t)
  state t := e.states t i
  runtime t := by by_cases h : t = 0 <;> simp [Program.Streaming.Input.Runtime, input, h]
  transition _ := rfl

def group : Group 1 e.k bank (failed e.fault) e.proposal :=
  ⟨fun i _ => e.device i⟩

theorem contact (i : Participant) {l t : Nat} (le : l ≤ t) :
    Contact e.group.buses l t (fun _ => e.action i t) ((e.device i).input t).rawInputs := by
  refine ⟨fun _ => t, fun _ _ => ⟨le, Nat.le_refl _⟩, ?_⟩
  have equal : e.group.buses.taps (fun _ => t) (fun _ => e.action i t) =
      e.send i t (e.states t) := by
    funext j
    cases h : failed e.fault j <;> simp [Buses.taps, group, Group.buses, send, device, h]
  rw [equal]
  exact (Election.bits _).read

theorem quiet (i : Participant) (l r : Nat) : Quiet (e.device i) l r := by
  intro j _ _
  by_cases h : j = 0 <;> simp [device, input, h]

theorem linked (width : 0 < e.k.val) : e.group.Linked 0 (fun _ => e.atFirst) := by
  constructor
  · intro i _
    constructor <;> rfl
  · intro i hi
    have h := e.contact i (l := 2) (t := Group.first e.k 0) (by unfold Group.first; omega)
    simp only [action, if_true] at h
    exact h
  · intro i hi
    exact ⟨_, e.contact i (by unfold second; omega)⟩
  exact fun i _ => e.quiet i _ _

theorem resident (width : 0 < e.k.val) :
    ∃ d, (d = true ↔ Both bank (value (failed e.fault) e.proposal (fun _ => e.atFirst))) ∧
      Valid (failed e.fault) e.proposal d ∧
      Window e.group.buses (e.k.val+7) (2*e.k.val+6) (fun _ => d) ∧
      ∀ i, failed e.fault i = false → ∀ u, 3*e.k.val+15 ≤ u → Terminal (e.states u i) d := by
  obtain ⟨d, pred, valid, ready, held⟩ := (e.linked width).finish (seven _)
  refine ⟨d, pred, valid, ?_, ?_⟩
  · unfold second Group.first at ready
    rw [show 0+2+e.k.val+5 = e.k.val+7 by omega,
        show 0+2+e.k.val+4+e.k.val = 2*e.k.val+6 by omega] at ready
    exact ready
  intro i good u after
  have le : deadline e.k (Group.first e.k 0) ≤ u := by unfold deadline second Group.first; omega
  exact (held i good).keep le (e.quiet i _ _)

end Trial

end Echo

end Pinwheel.Collective.Seven
