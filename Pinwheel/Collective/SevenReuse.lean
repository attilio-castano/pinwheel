import Pinwheel.Collective.SevenFeedback

/-! After inspecting a drained, retained decision, RELEASE and a gap
of any length suffice to prepare the next START up to tag exhaustion. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

def release (g k : BitVec 16) (z : BitVec 2) : Input :=
  {command := 4, expectedGeneration := g, expectedTransfer := k, rawInputs := z}

def Ready (s : State a) (g k : BitVec 16) :=
  s.phase.retained = true ∧ s.drained = true ∧ s.generation = g ∧ s.transfer = k

variable {a : Nat} {s : State a} {g k : BitVec 16}

def rest (p : Program) (s : State a) : List (BitVec 2) → State a
  | [] => s
  | x :: h => step p (idle x) (rest p s h)

def Returned (s : State a) (p : Program) (g k : BitVec 16) :=
  s.phase = .free ∧ s.pins = p.idle ∧ s.generation = g ∧ s.transfer = k

theorem Ready.accept (ok : Ready s g k) (z) :
    s.canRelease (release g k z) = true := by
  rcases ok with ⟨done,empty,gen,tag⟩
  simp [State.canRelease,State.owned,release,done,empty,gen,tag]

theorem Ready.next (ok : Ready s g k) (p z h) :
    Returned (rest p (step p (release g k z) s) h) p g k := by
  induction h
  · rw [rest,step,ok.accept]
    exact ⟨rfl,rfl,ok.2.2⟩
  rename_i x h ih
  rw [rest,idle_free _ _ _ ih.1]
  exact ih

theorem Returned.available {p : Program} (ok : Returned s p g k) :
    Free s ↔ k ≠ 65535#16 := by
  simp [Free,ok.1,ok.2.2.2]

theorem exhausted (s : State a) (end' : s.transfer = 65535#16) (i : Input) :
    s.canStart i = false := by
  simp [State.canStart,end']

end Pinwheel.Collective.Seven.Machine
