import Pinwheel.Collective.SevenSplit

/-! Limits from clamping. A clamped bus is a constant
observation, even if honest transmissions depend on earlier samples. -/
namespace Pinwheel.Collective.Seven

/-- What a successful, agreeing decision would have to imply. -/
def Solves (j : Participant) (x y : Participant → Bool) : Prop :=
  ∃ d, Valid (failed (some j)) x d ∧ ∀ i, i ≠ j → y i = d

def allSay (v : Bool) : Participant → Bool := fun _ => v

variable {j i : Participant} {v : Bool} {y : Participant → Bool}

theorem Solves.same (ok : Solves j (allSay v) y) (good : i ≠ j) : y i = v := by
  obtain ⟨d, right, equal⟩ := ok
  exact (equal i good).trans (right v (fun _ _ => rfl))

/-- With one common voting net a faulty driver can hold the entire
observed history constant. Each honest decision is then a function
of identity and own input alone. No such functions work. -/
theorem oneWire (localBit : Participant → Bool → Bool)
    {k : Participant} (left : i ≠ j) (right : k ≠ j) (different : i ≠ k) :
    ¬∀ x : Participant → Bool, Solves j x (fun m => localBit m (x m)) := by
  intro ok
  have no : localBit i false = false := (ok (allSay false)).same left
  have yes : localBit k true = true := (ok (allSay true)).same right
  obtain ⟨d, _, same⟩ := ok (fun m => decide (m = k))
  have a := same i left
  have b := same k right
  simp [different, no] at a
  simp [yes] at b
  exact Bool.false_ne_true (a.symm.trans b)

abbrev Transcript := List (Side → Bool)

/-- Allow arbitrary deterministic memory, computation and transmission
on one's assigned bank. Time is the length of the transcript.
There is no third observation or private inter-device communication. -/
structure Strategy where
  send : Participant → Bool → Transcript → Bool
  read : Participant → Bool → Transcript → Bool

namespace Strategy

variable (p : Strategy) {n : Nat} {x z : Participant → Bool}

/-- True means low. Participant j holds its bank low forever. The
newest sample comes first in the list. -/
def trace (j : Participant) (x : Participant → Bool) : Nat → Transcript
  | 0 => []
  | k+1 =>
    let h := trace j x k
    (fun s => bank j == s ||
      (List.finRange 7).any (fun m => bank m == s && p.send m (x m) h)) :: h

def output (j : Participant) (x : Participant → Bool) (n : Nat) (i : Participant) : Bool :=
  p.read i (x i) (p.trace j x n)

def Works (n : Nat) : Prop :=
  ∀ j x, Solves j x (p.output j x n)

/-- A necessary property if the only variable terminal record is
fixed-length RX from a single lane chosen by identity and input.
A constant low lane yields the same record at every capture time.
Only require this for the clamped executions themselves. -/
def SingleLane (n : Nat) (lane : Participant → Bool → Side) : Prop :=
  ∀ j x i, i ≠ j → lane i (x i) = bank j →
    p.output j x n i = p.output j (allSay (x i)) n i

theorem hidden (same : ∀ k, bank k ≠ bank j → x k = z k) :
    p.trace j x n = p.trace j z n := by
  induction n
  · rfl
  rename_i k ih
  simp only [trace, ih]
  apply congrArg (fun g => g :: p.trace j z k)
  funext s
  by_cases jam : bank j = s
  · simp [jam]
  congr 2
  funext m
  by_cases watch : bank m = s
  · have neq : bank m ≠ bank j := by rw [watch]; exact Ne.symm jam
    rw [same m neq]
  simp [beq_eq_false_iff_ne.mpr watch]

theorem mustLookAcross {lane} (ok : p.Works n) (one : p.SingleLane n lane)
    (good : i ≠ j) (sameSide : bank i = bank j) {k : Participant}
    (other : bank k ≠ bank j) (b : Bool) : lane i b ≠ bank j := by
  intro choose
  let y := fun m => if m = i then b else !b
  have proposal : y i = b := by simp [y]
  have otherSide : ∀ m, bank m ≠ bank j → y m = allSay (!b) m := by
    intro m h
    have neq : m ≠ i := fun eq => h (eq ▸ sameSide)
    simp [y, neq, allSay]
  have safe : k ≠ j := fun eq => other (congrArg bank eq)
  have vote : p.output j y n i = b := by
    rw [one j y i good (by rw [proposal, choose]), proposal]
    exact (ok j _).same good
  have rest : p.output j y n k = (!b) := by
    have equal : p.output j y n k = p.output j (allSay (!b)) n k := by
      rw [output, output, p.hidden otherSide, otherSide k other]
    exact equal.trans ((ok j _).same safe)
  obtain ⟨d, _, equal⟩ := ok j y
  have impossible := vote.symm.trans ((equal i good).trans ((equal k safe).symm.trans rest))
  cases b <;> contradiction

/-- No always-successful fixed-length single-RX-lane record on the
given two banks, however adaptive the contributions or sampling times.
The lane may even depend on identity and private input. -/
theorem noSingleLane (lane) (one : p.SingleLane n lane) : ¬p.Works n := by
  intro ok
  have left := p.mustLookAcross ok one (i := 0) (j := 2) (k := 3)
    (by decide) rfl (by decide) false
  have right := p.mustLookAcross ok one (i := 1) (j := 2) (k := 3)
    (by decide) rfl (by decide) true
  let y : Participant → Bool := fun i => decide (i = 1)
  have zero : lane 0 (y 0) = bank 3 := by
    change lane 0 false ≠ false at left
    exact (Bool.not_eq_false _).mp left
  have unit : lane 1 (y 1) = bank 3 := by
    change lane 1 true ≠ false at right
    exact (Bool.not_eq_false _).mp right
  have a : p.output 3 y n 0 = false :=
    (one 3 y 0 (by decide) zero).trans ((ok 3 _).same (by decide))
  have b : p.output 3 y n 1 = true :=
    (one 3 y 1 (by decide) unit).trans ((ok 3 _).same (by decide))
  obtain ⟨_, _, same⟩ := ok 3 y
  exact Bool.false_ne_true (a.symm.trans ((same 0 (by decide)).trans
    ((same 1 (by decide)).symm.trans b)))

end Strategy

end Pinwheel.Collective.Seven
