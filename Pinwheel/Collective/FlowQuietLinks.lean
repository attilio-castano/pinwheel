import Pinwheel.Collective.FlowQuietInstall

/-! Ten pulled-up nets. Tap lags are fixed but may differ
between any source pad and receiver. No arrival is allowed
before time zero. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

inductive Net where
  | blockA | blockB | grant | strobe | job | veto (i : Fin 3) | race | question
  deriving DecidableEq, Repr

def nets : List Net := [.blockA,.blockB,.grant,.strobe,.job,
  .veto 0,.veto 1,.veto 2,.race,.question]

abbrev Pad := Role × Fin 2

def group {n : Nat} (f : Fin n → Role) (pad : Fin 2)
    (keep : Fin n → Bool := fun _ => true) : List Pad :=
  ((List.finRange n).filter keep).map fun i => (f i,pad)

def sources : Net → List Pad
  | .blockA => group Role.jobA 1 (fun j => j == 2 || j == 4)
  | .blockB => group Role.jobB 1 (fun j => decide (j.val < 5))
  | .grant => group Role.jobA 0 ++ group Role.jobB 0
  | .strobe => [(.clock,0)]
  | .job => [(.gap,0),(.clock,1)]
  | .veto i => [(.column i,0)]
  | .race => group Role.crew 0 ++ [(.gap,1)]
  | .question => [(.table,0)]

def connection : Role → Fin 2 → Option Net
  | .jobA j, k => if k=0 ∧ 4 ≤ j.val then some .blockA else none
  | .jobB j, k => if k=0 ∧ 1 ≤ j.val then some .blockB else none
  | .gap, k => some (if k=0 then .grant else .strobe)
  | .crew i, k => some (if k=0 then .job else .veto i)
  | .rx, k => some (if k=0 then .race else .question)
  | _, _ => none

def inputs (i : Role) (k : Fin 2) :=
  ((connection i k).map sources).getD []

abbrev Lags := Pad → Role → Lag

/-- Permit longer delays only on the two blocker buses. -/
structure Board where
  usual : Lags
  blockers : Pad → Role → Arrival

def ordinary (l : Lags) : Board :=
  ⟨l, fun j i => .within (l j i)⟩

instance : Coe Lags Board := ⟨ordinary⟩

def Board.distance (l : Board) (j : Pad) (i : Role) :=
  match i with
  | .jobA _ | .jobB _ => (l.blockers j i).delay.val
  | _ => (l.usual j i).val

abbrev Waves := Pad → Signal

def travel (v : Signal) (u t : Nat) := u ≤ t ∧ v (t-u)

def wire (l : Board) (w : Waves) (i : Role) (k : Fin 2) (t : Nat) :=
  ∃ j ∈ inputs i k, travel (w j) (l.distance j i) t

variable {l : Board} {w v : Waves} {i : Role} {k : Fin 2} {t : Nat}

theorem wiring : nets.length = 10 ∧ nets.Nodup ∧ (nets.map sources).Nodup ∧
    (nets.map sources).flatten.Nodup ∧ (nets.map sources).flatten.length = 30 ∧
    (ports.map fun r => (inputs r 0).length + (inputs r 1).length).sum = 56 := by
  decide +kernel

theorem live : ∀ n : Net, n ∈ nets ∧ ∃ i ∈ ports, ∃ j, connection i j = some n := by
  intro n
  cases n <;> try decide +kernel
  rename_i i
  exact (by decide +kernel : ∀ j : Fin 3, Net.veto j ∈ nets ∧
    ∃ i ∈ ports, ∃ k, connection i k = some (.veto j)) i

theorem causal (same : ∀ j : Pad, ∀ u ≤ t, w j u ↔ v j u) :
    wire l w i k t ↔ wire l v i k t := by
  simp only [wire,travel,same _ _ (Nat.sub_le t _)]

theorem fromGroup {n : Nat} (f : Fin n → Role) (k : Fin 2)
    (keep : Fin n → Bool) (P : Pad → Prop) :
    (∃ j ∈ group f k keep, P j) ↔ ∃ a : Fin n, keep a ∧ P (f a,k) := by
  simp only [group,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  grind

open Classical in
noncomputable def rawPair (sink0 sink1 : Prop) : BitVec 2 :=
  if sink0 then (if sink1 then 0 else 2) else (if sink1 then 1 else 3)

noncomputable def pinsIn (l : Board) (w : Waves) (i : Role) (t : Nat) :=
  rawPair (wire l w i 0 t) (wire l w i 1 t)

variable (x y : Prop)

theorem pinsCausal (same : ∀ j : Pad, ∀ u ≤ t, w j u ↔ v j u) :
    pinsIn l w i t = pinsIn l v i t := by
  unfold pinsIn
  rw [causal same,causal same]

theorem freePair : request.test.matches (rawPair x y) ↔ ¬x := by
  by_cases a : x <;> by_cases b : y <;> simp [rawPair,a,b] <;> rfl

theorem emptyPair : find.test.matches (rawPair x y) ↔ y ∧ ¬x := by
  by_cases a : x <;> by_cases b : y <;> simp [rawPair,a,b] <;> rfl

theorem callPair (j : Nat) : (offer j).test.matches (rawPair x y) ↔ x ∧ ¬y := by
  by_cases a : x <;> by_cases b : y <;> simp [rawPair,a,b,offer,Gate.test,Guard.matches]

theorem takePair : reader.test.matches (rawPair x y) ↔ x := by
  by_cases a : x <;> by_cases b : y <;> simp [rawPair,a,b] <;> rfl

theorem valuePair : (rawPair x y)[1] ↔ ¬y := by
  by_cases a : x <;> by_cases b : y <;> simp [rawPair,a,b] <;> rfl

end Machine

end Pinwheel.Collective.Flow.Quiet
