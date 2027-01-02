import Pinwheel.Collective.FlowQuietPads
import Pinwheel.Collective.FlowQuietQuestion

/-! Time the question cell. The pulse is advanced by its low
interval, so the first HIGH begins at the requested origin.
A constant zero also sinks at the last fetch. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

def width (s : Pattern) := 9*s.sinks

def flat (s : Pattern) := s.sinks == 0 || s.sinks == s.size

def base (s : Pattern) := if flat s then 0 else s.period - width s

def table (s : Pattern) : Row :=
  if flat s then
    let z := if s.sinks = 0 then 0 else 1
    {low := Fin.ofNat 256 (s.period-3), base := z, top := z}
  else
    {low := Fin.ofNat 256 (s.period - width s - 2),
     high := Fin.ofNat 256 (width s - 1), top := 1}

def align (s : Pattern) := s.origin - base s - 92
def start (s : Pattern) := 92 + align s
def endAt (s : Pattern) := start s + s.period*s.cycles

def tableCode (s : Pattern) := [(block 0 (align s)).op,(table s).op,.halt]

def driven (s : Pattern) (t : Nat) :=
  s.waveform t ∨ (s.sinks = s.size ∧ t = endAt s)

variable {s : Pattern} {m : Mask}

theorem fits : ∀ m, let v := question m
    4 ≤ align v ∧ align v ≤ 514 ∧ (table v).period = v.period ∧
    (table v).test = none ∧ (table v).receive = false ∧ (table v).stream ∧
    v.origin = start v + base v ∧ base v < v.period ∧
    0 < v.cycles ∧ 525 ≤ endAt v ∧ endAt v ≤ 570 ∧
    (v.sinks = v.size → endAt v = 552) := by
  decide +kernel

theorem shape : ∀ m, let v := question m
    ((table v).base = if v.sinks = v.size then 1 else 0) ∧
    (flat v → (table v).top = (table v).base) ∧
    (¬ flat v → (table v).top = 1 ∧ (table v).low.val + 2 = base v) := by
  decide +kernel

theorem levels (m : Mask) (k : Nat) :
    let v := question m
    CellRun.level (table v) k = if base v ≤ k%v.period ∧ 0 < v.sinks then 1 else 0 := by
  intro v
  obtain ⟨a0,b,c⟩ := shape m
  have e : (table v).period = v.period := (fits m).2.2.1
  unfold CellRun.level
  rw [e]
  change (table v).base = (if v.sinks = v.size then 1 else 0) at a0
  by_cases f0 : flat v
  · rw [b f0,ite_self,a0]
    have z : v.sinks = 0 ∨ v.sinks = v.size := by simpa [flat] using f0
    have pos : 0 < v.size := by have h : v.size = 2 ∨ v.size = 4 := (Pattern.valid m).1; omega
    simp only [base,f0,if_true]
    split <;> split <;> first | rfl | omega
  obtain ⟨x,y⟩ := c f0
  have z : v.sinks ≠ 0 ∧ v.sinks ≠ v.size := by simpa [flat] using f0
  rw [x,y,a0]
  rw [if_neg z.2]
  have same : base (question m) = base v := rfl
  split <;> split <;> first | rfl | omega

theorem sync : ∀ m, let v := question m
    (v.period = 18 ∨ v.period = 36) ∧ v.origin = start v + base v ∧
    (v.sinks = 0 ∨ v.period = base v + 9*v.sinks) := by
  decide +kernel

theorem timing (m : Mask) (t : Nat) :
    let v := question m
    v.waveform t ↔ start v ≤ t ∧ t < endAt v ∧
      base v ≤ (t-start v)%v.period ∧ 0 < v.sinks := by
  intro v
  have hs : (v.period = 18 ∨ v.period = 36) ∧ v.origin = start v + base v ∧
      (v.sinks = 0 ∨ v.period = base v + 9*v.sinks) := sync m
  unfold Pattern.waveform During endAt
  obtain ⟨p0,y,z0⟩ := hs
  rw [y]
  rcases p0 with e|e <;> rw [e] at z0 ⊢ <;> omega

end Machine

end Pinwheel.Collective.Flow.Quiet
