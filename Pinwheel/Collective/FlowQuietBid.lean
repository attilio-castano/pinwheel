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

def jobCode (j : Nat) (v : Copy) (d : Dial) :=
  request.code (d.first j) ++ (delay v.mask (29+d.refund j) 7).op :: v.tail

def localTime (r : Route e) (x : Request) (k : Nat) :=
  r.start k - 5 + pos r x k

def launchTime (r : Route e) (x : Request) (k : Nat) :=
  slot k - 5 + pos r x k

variable {e : Graph} {x : Request} {v : Copy} {route : Route e}

def Listens (h : Execution a p) (r : Route e) (x : Request) (k : Nat) :=
  Senses h request (fun t => ¬busy r x k t) (r.start k) (r.start k+wait r x k)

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

theorem launch (small : k < 6) (s : Loaded h (jobCode k v (route.dial k)) (x k).toNat)
    (sense : Listens h route x k) : Next h (localTime route x k) := by
  have b : 238 ≤ route.start k ∧ route.start k ≤ 436 := by
    have a0 := (route.dial k).bounds (j:=k)
    unfold Route.start
    unfold slot at a0
    omega
  have g0 : Scheduled h request (route.start k) (x k).toNat := Loaded.guard
    (ops:=(delay v.mask (29+(route.dial k).refund k) 7).op :: v.tail) s
    (by change 96+5 ≤ route.start k; omega)
    (by change route.start k ≤ 606+5; omega)
  unfold localTime pos
  cases y : x k
  · rw [y] at g0
    have a0 := g0.omit
    have same : 92+request.lead (route.start k) = route.start k-5 := by
      change 92+(route.start k-92-5) = route.start k-5
      omega
    rw [same] at a0
    exact a0
  rw [y] at g0
  have hit : Ready h request (route.start k) (route.start k + wait route x k) :=
    Ready.of (Quiet.guard route x small y) sense
  have z0 := g0.next hit rfl
  rw [show route.start k+wait route x k+4+request.high.val = route.start k-5+(9+wait route x k) by
    change route.start k+wait route x k+4+0 = _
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

theorem paid (small : k < 6) :
    localTime route x k + (route.dial k).refund k = launchTime route x k ∧
    2 ≤ 29 + (route.dial k).refund k ∧ 29 + (route.dial k).refund k ≤ 257 := by
  have b := (route.dial k).bounds (j:=k)
  unfold launchTime localTime Route.start
  unfold slot at b ⊢
  omega

end Machine

end Pinwheel.Collective.Flow.Quiet
