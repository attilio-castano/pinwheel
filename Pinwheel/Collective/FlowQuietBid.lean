import Pinwheel.Collective.FlowQuietPads

/-! One image per incoming request. Count zero skips the
guard. Count one either wins immediately or waits for release.
Both cases start the same pulse row at the resulting offset. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

open Admit Return

inductive Copy where
  | single | together | later
  deriving DecidableEq, Repr

def left (i : Nat) : Copy :=
  if i = 2 then .later else if i = 4 then .together else .single
def right (i : Nat) : Copy := if i < 5 then .together else .single

def Copy.mask (v : Copy) : BitVec 3 := if v = .together then 3 else 1

def Copy.tail (v : Copy) :=
  if v = .later then [(delay 2 28 7).op,.halt] else [.halt]

def request : Gate := {mask := 1, value := 1, budget := 7, low := 5}

def jobCode (j : Nat) (v : Copy) :=
  request.code (slot j) ++ (delay v.mask 29 7).op :: v.tail

def launchTime (r : Route e) (x : Request) (k : Nat) :=
  slot k - 5 + pos r x k

variable {e : Graph} {x : Request} {v : Copy} {route : Route e}

def Listens (h : Execution a p) (r : Route e) (x : Request) (k : Nat) :=
  Senses h request (fun t => ¬busy r x k t) (slot k) (slot k+wait r x k)

def linked (e : Graph) (j : Nat) (v : Copy) :=
  ∀ i, (i < 6 ∧ e i j) ↔
    (v = .together ∧ i = j+1) ∨ (v = .later ∧ i = j+2)

theorem tapA : linked Edit.left k (left k) := by
  intro i
  simp [Edit.left,left]
  grind

theorem tapB : linked Edit.right k (right k) := by
  intro i
  simp [Edit.right,right]
  grind

theorem launch (small : k < 6) (s : Loaded h (jobCode k v) (x k).toNat)
    (sense : Listens h route x k) : Next h (launchTime route x k) := by
  have g0 : Scheduled h request (slot k) (x k).toNat := Loaded.guard
    (ops:=(delay v.mask 29 7).op :: v.tail) s
    (by change 96+5 ≤ slot k; unfold slot; omega)
    (by change slot k ≤ 606+5; unfold slot; omega)
  unfold launchTime pos
  cases y : x k
  · rw [y] at g0
    have a0 := g0.omit
    have same : 92+request.lead (slot k) = slot k-5 := by
      change 92+(slot k-92-5) = slot k-5
      unfold slot
      omega
    rw [same] at a0
    exact a0
  rw [y] at g0
  have hit : Ready h request (slot k) (slot k + wait route x k) :=
    Ready.of (Quiet.guard route x small y) sense
  have z0 := g0.next hit rfl
  rw [show slot k+wait route x k+4+request.high.val = slot k-5+(9+wait route x k) by
    change slot k+wait route x k+4+0 = _
    unfold slot
    omega] at z0
  exact z0

def forward (s t : Nat) := During t (s+30) 7

def repeatAt (v : Copy) (s t : Nat) :=
  (v = .together ∧ forward s t) ∨ (v = .later ∧ forward (s+36) t)

def announce (r : Route e) (x : Request) (k t : Nat) :=
  pulse (k+1) (pos r x k) 0 t

def inhibit (r : Route e) (x : Request) (k t : Nat) :=
  ∃ i < 6, e i k ∧ pulse i (pos r x k) 0 t

theorem grant : announce route x k = forward (launchTime route x k) := by
  funext t
  apply propext
  unfold announce forward launchTime pulse During slot
  simp only [Fin.val_zero]
  omega

theorem copy (l : linked e k v) :
    inhibit route x k = repeatAt v (launchTime route x k) := by
  funext t
  apply propext
  have eq (i : Nat) : (i<6 ∧ e i k ∧ pulse i (pos route x k) 0 t) ↔
      (i<6 ∧ e i k) ∧ pulse i (pos route x k) 0 t := and_assoc.symm
  unfold inhibit repeatAt
  simp only [eq]
  simp only [show ∀ i, (i < 6 ∧ e i k) ↔ _ from l]
  unfold pulse forward During launchTime slot
  simp only [Fin.val_zero]
  constructor
  · rintro ⟨i,h0,b⟩
    rcases h0 with ⟨c,rfl⟩|⟨c,rfl⟩
    · exact Or.inl ⟨c,by omega⟩
    exact Or.inr ⟨c,by omega⟩
  rintro (⟨c,b⟩|⟨c,b⟩)
  · exact ⟨k+1,Or.inl ⟨c,rfl⟩,by omega⟩
  exact ⟨k+2,Or.inr ⟨c,rfl⟩,by omega⟩

theorem bidTime (small : k < 6) :
    90 ≤ launchTime route x k ∧ launchTime route x k ≤ 447 := by
  have good := valid (i:=k) route x
  unfold Position at good
  unfold launchTime slot
  omega

end Machine

end Pinwheel.Collective.Flow.Quiet
