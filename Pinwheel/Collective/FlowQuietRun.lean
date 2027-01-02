import Pinwheel.Collective.FlowQuietSample

/-! One simultaneous START at the runtime interface.
Ignore host payload fields on idle ticks. This also permits
an independent serial frontend to supply the schedule. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

abbrev Script := Role → Nat → Input

structure Launched (host : Script) : Prop where
  runtime : ∀ i t, (host i t).Runtime
  cmd : ∀ i t, (host i t).command = if t=90 then 3 else 0
  generation : ∀ i, (host i 90).expectedGeneration = 1
  amount : ∀ i, (host i 90).startCount.toNat = count d i
  quiet : ∀ i t, (host i t).txPush = false ∧ (host i t).rxPop = false

def once : Script := fun i t =>
  {command := if t=90 then 3 else 0
   startCount := BitVec.ofNat 16 (count d i)
   expectedGeneration := 1}

def feed (host : Script) (i : Role) (t : Nat) (raw : BitVec 2) : Input :=
  {host i t with rawInputs := raw}

def freshState : State 1 := {generation := 1}

variable {d} {host : Script} {i : Role} {a : Nat} {p : Program} {h : Execution a p}

theorem single (d : Setup) : Launched d (once d) := by
  refine ⟨?_,fun _ _ => rfl,fun _ => rfl,?_,fun _ _ => ⟨rfl,rfl⟩⟩
  · intro i t
    by_cases e : t = 90 <;> simp [once,Program.Streaming.Input.Runtime,e]
  intro i
  have := counts d i
  simp only [once,BitVec.toNat_ofNat]
  omega

theorem Launched.live (z : Launched d host) (i : Role) (t : Nat) (raw : BitVec 2) :
    (feed host i t raw).Runtime := by
  exact z.runtime i t

theorem prepared (init : (h.state 0).phase = .free ∧ (h.state 0).pins = {} ∧
      (h.state 0).generation = 1 ∧ (h.state 0).transfer = 0)
    (cmd : ∀ t, (h.input t).command = if t=90 then 3 else 0) (before : t ≤ 90) :
    (h.state t).phase = .free ∧ (h.state t).pins = {} ∧
      (h.state t).generation = 1 ∧ (h.state t).transfer = 0 := by
  induction t
  · exact init
  rename_i t ih
  obtain ⟨ph,pins,g,tr⟩ := ih (by omega)
  rw [h.transition]
  simp [Program.StreamingReady.step,(h.runtime _).1,cmd,show t ≠ 90 by omega,
    Program.StreamingReady.clock,engine,ph,pins,g,tr]

def play (d : Setup) (host : Script) (i : Role) (raw : Nat → BitVec 2) : Nat → State 1
  | 0 => freshState
  | t+1 => Program.StreamingReady.step (chip d i) (feed host i t (raw t)) (play d host i raw t)

def trial (z : Launched d host) (i : Role) (raw : Nat → BitVec 2) :
    Execution 1 (chip d i) where
  input t := feed host i t (raw t)
  state := play d host i raw
  runtime t := z.live i t _
  transition _ := rfl

theorem ready (z : Launched d host) (raw : Nat → BitVec 2) :
    Loaded (trial z i raw) (source d i) (count d i) := by
  let e := trial z i raw
  have cmd : ∀ t, (e.input t).command = if t=90 then 3 else 0 := z.cmd i
  have pre := fun t => prepared (h:=e) (t:=t) ⟨rfl,rfl,rfl,rfl⟩ cmd
  apply loaded (image:=image d i)
  refine ⟨⟨by rw [cmd]; rfl,?_,z.amount i⟩,rfl,fun t a => (pre t a).2.1,?_⟩
  · have ⟨ph,_,g,tr⟩ := pre 90 (Nat.le_refl _)
    have gen : (e.input 90).expectedGeneration = 1 := z.generation i
    change (e.state 90).canStart (e.input 90)
    simp only [State.canStart,ph,g,tr,gen]
    rfl
  intro t gt
  rw [cmd,if_neg (by omega)]
  decide

theorem stable {u : Nat} (z : Launched d host) (raw : Nat → BitVec 2)
    (done : Done (trial z i raw) u) (late : u < t) :
    (play d host i raw t).phase = .completed ∧ (play d host i raw t).pins = {} := by
  refine ⟨?_,done.after t late⟩
  let e := trial z i raw
  have cmd : ∀ t, (e.input t).command = if t=90 then 3 else 0 := z.cmd i
  have y := done.completed
  have le : 90 ≤ u := by
    apply Nat.le_of_not_lt
    intro early
    have eq := (prepared (h:=e) (t:=u+1) ⟨rfl,rfl,rfl,rfl⟩ cmd (by omega)).1
    rw [eq] at y
    contradiction
  change (e.state t).phase = .completed
  induction t
  · omega
  rename_i t ih
  rcases Nat.eq_or_lt_of_le (show u ≤ t by omega) with rfl|v
  · exact y
  rw [e.transition]
  simp [Program.StreamingReady.step,(e.runtime _).1,cmd,show t ≠ 90 by omega,
    Program.StreamingReady.clock,engine,ih v]

end Machine

end Pinwheel.Collective.Flow.Quiet
