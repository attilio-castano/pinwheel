import Pinwheel.Collective.EchoCell

/-! Every participant samples the same AND, including passive parties
that supply ones throughout. The two driven clocks allow independent
variation of each path by one whole tick at each observation. -/
namespace Pinwheel.Collective.Echo

open Program.StreamingReady Pipeline Duration

structure Network (r : Nat) where
  node : Fin r → Node
  log : ∀ i, Ledger (node i)
  tap : Fin r → Fin r → Nat → Nat
  causal : ∀ i j t, tap i j t ≤ t
  recent : ∀ i j t, t ≤ tap i j t + 1
  wired : ∀ i t, raw (node i) t ↔ ∀ j, ((node j).state (tap i j t)).pins.enabled = 0

variable {r t : Nat} {u : Network r} {b : Bool} {cs : List (Column r)} {c : Column r}

def feed (cs : List (Column r)) (i : Fin r) := (cs.map fun a => a i) ++ [true]

structure OnLine (u : Network r) (t : Nat) (b : Bool) (cs : List (Column r)) : Prop where
  start : ∀ i, Entry (u.node i) (t+1) (feed cs i)
  initial : ∀ i, raw (u.node i) t = b

def stop (t n : Nat) := t+3*n+5

def stored (u : Network r) (i : Fin r) (t : Nat) :=
  let recd := (u.log i).record t
  recd.exported ++ recd.rxQueued.flatMap Program.Streaming.Chunk.rxBits ++
    ((u.node i).state t).pendingRx

theorem OnLine.next (w : OnLine u t b (c::cs)) : OnLine u (t+3) (all c) cs := by
  constructor
  · intro i
    exact (w.start i).tail (u.log i) (by simp)
  intro i
  rw [Bool.eq_iff_iff, u.wired, all, decide_eq_true_eq]
  apply forall_congr'
  intro j
  have lo := u.recent i j (t+3)
  have hi := u.causal i j (t+3)
  have atTap : ((u.node j).state (u.tap i j (t+3))).pins = pin (c j) := by
    obtain ⟨first, second, _⟩ := (w.start j).step (u.log j)
    rcases show u.tap i j (t+3) = t+2 ∨ u.tap i j (t+3) = t+3 by omega with eq | eq
    · rw [eq]; exact first
    rw [eq]; exact second
  rw [atTap]
  cases c j <;> decide

theorem OnLine.finish (w : OnLine u t b cs) (i : Fin r) :
    ((u.node i).state (stop t cs.length)).phase = .completed ∧
    ((u.log i).record (stop t cs.length)).captured =
      ((u.log i).record (t+1)).captured ++ b :: cs.map all := by
  induction cs generalizing t b
  · have endAt := (w.start i).doneStep (u.log i)
    rw [w.initial i] at endAt
    exact endAt
  rename_i c cs ih
  obtain ⟨last, take⟩ := ih w.next
  have start := ((w.start i).step (u.log i)).2.2.2
  rw [List.length_cons, show stop t (cs.length+1) = stop (t+3) cs.length by unfold stop; omega]
  refine ⟨last, ?_⟩
  rw [take, show t+3+1 = t+4 by omega, start, w.initial, List.append_assoc]
  rfl

theorem OnLine.delivered (w : OnLine u t true cs) (i : Fin r)
    (empty : ((u.log i).record (t+1)).captured = []) :
    ((u.node i).state (stop t cs.length)).phase = .completed ∧
    stored u i (stop t cs.length) = true :: cs.map all := by
  obtain ⟨last, take⟩ := w.finish i
  rw [empty, List.nil_append] at take
  exact ⟨last, ((u.log i).consistent _).2.rxOrder.symm.trans take⟩

theorem clocks : stop 336 7 = 362 ∧ stop 336 (9*7) = 530 := by
  decide +kernel

end Pinwheel.Collective.Echo
