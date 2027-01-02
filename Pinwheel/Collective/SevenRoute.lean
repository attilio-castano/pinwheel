import Pinwheel.Collective.SevenReturn
import Pinwheel.Collective.SevenOne

/-! A counterfactual data source for an unguarded receive.
Every other action, including launching, sampling, shifting,
queueing and finishing, uses the existing program machine. -/
namespace Pinwheel.Collective.Seven.Route

open Program.StreamingReady
open Machine (fill tick move actual ahead idle fresh start)

variable {l : Fin 256} {x d : Bool} {k : Nat} {s : State 1}
  {w : BitVec 2}

/-- At the input of the existing RX shift, both lanes supply
the same bit. TRUE is two active lows. -/
def copy (d : Bool) : BitVec 2 := if d then 3 else 0

def measure (u : BitVec 2) := copy (test.matches u)

def route (s : State a) : State a :=
  if s.phase = .low ∧ s.captures then
    {s with samplerSecond := measure s.samplerSecond}
  else s

def vote (l : Fin 256) (x : Bool) : Instruction :=
  .stream {lowDuration := l, lowPins := {enabled := if x then 1 else 0},
           highPins := {enabled := if x then 1 else 0}, receive := true} none

def image (l : Fin 256) (x : Bool) : Program := ⟨(Vector.replicate 64 .halt).set 0 (vote l x), 1, {}⟩

def exec (l : Fin 256) (x : Bool) : List (BitVec 2) → State 1
  | [] => fresh 1
  | r :: h => step (image l x) (if h.isEmpty then start 1 r else idle r) (route (exec l x h))

def Answer (s : State 1) (d : Bool) : Prop :=
  s.phase = .completed ∧ s.pins = {} ∧ s.rx.count.val = 1 ∧
  s.rx.peek = ⟨if d then 1 else 0,0⟩ ∧ s.rxProduced = 1 ∧ s.rxPopped = 0

instance (s d) : Decidable (Answer s d) := by
  unfold Answer
  infer_instance

def ref (l : Fin 256) (x d : Bool) : Nat → State 1
  | 0 => ahead 1 (image l x) 1 []
  | k+1 => tick (image l x) (ref l x d k) (if k = l.val+1 then copy d else 0)

def Expected (l : Fin 256) (x d : Bool) (k : Nat) (s : State 1) :=
  s.phase ≠ .waiting ∧
  (s.captures = true ↔ k = l.val+1) ∧
  (k = l.val+1 → s.phase = .low ∧ s.current = vote l x) ∧
  s.pins = (if k ≤ l.val+3 ∧ x then {enabled := 1} else {}) ∧
  (l.val+4 ≤ k → Answer s d)

instance (l x d k s) : Decidable (Expected l x d k s) := by
  unfold Expected
  infer_instance

def Schedule (l : Fin 256) :=
  ∀ x d, ∀ k : Fin (l.val+5), Expected l x d k.val (ref l x d k.val)

theorem early : Schedule 1 := by
  unfold Schedule
  decide +kernel

theorem aligned : Schedule 8 := by
  unfold Schedule
  decide +kernel

theorem hold (saved : Answer s d) (p : Program) (u) :
    fill (tick p s u) 0 0 = fill s 0 0 := by
  have ph := saved.1
  simp [Machine.tick,clock,engine,fill,ph,Machine.idle,State.hostPop,State.hostPush,
    State.enginePush,State.timedOut,State.captures,State.emittingCapture,
    State.enginePop,Program.Streaming.Queue.tick,Program.Streaming.Queue.willPush,
    Program.Streaming.Queue.willPop]

theorem keep (saved : Answer s d) (p : Program) (u) :
    Answer (tick p s u) d := by
  change Answer (fill (tick p s u) 0 0) d
  rw [hold saved]
  exact saved

theorem fixed (cert : Schedule l) (x d k) : Expected l x d k (ref l x d k) := by
  induction k
  · exact cert x d 0
  rename_i k ih
  by_cases late : l.val+4 ≤ k
  · have stable : ∀ q, Answer q d → Expected l x d (k+1) q := by
      intro q done
      simp [Expected,done,done.1,done.2.1,State.captures,show k ≠ l.val by omega,
        show ¬k+1 ≤ l.val+3 by omega]
    exact stable _ (keep (ih.2.2.2.2 late) (image l x) (if k = l.val+1 then copy d else 0))
  exact cert x d ⟨k+1,by omega⟩

/-- With only LOW enabled, FETCH brings back the sink. -/
def interrupted : Instruction :=
  .stream {lowDuration := 1, lowPins := {enabled := 1}, receive := true} none

def interruptedAt (k : Nat) :=
  (actual 1 ⟨(Vector.replicate 64 .halt).set 0 interrupted,1,{}⟩ 1
    (List.replicate k 3)).pins.enabled[0]

theorem rebound : (List.range 8).map interruptedAt =
    [false,false,true,true,true,false,true,false] := by
  decide +kernel

theorem ready (s : State 1) (u v) :
    (fill s u v).captures = s.captures ∨ s.phase = .waiting := by
  by_cases h : s.phase = .waiting
  · exact .inr h
  have off : (s.phase == Phase.waiting) = false := by cases e : s.phase <;> first | rfl | contradiction
  left
  simp [State.captures,fill,off]

theorem advance (ex : Expected l x d k s) (atSample : k = l.val+1 → test.matches w = d) (u v) :
    step (image l x) (idle u) (route (fill s v w)) =
      fill (tick (image l x) s (if k = l.val+1 then copy d else 0)) u v := by
  have cap := (ready s v w).resolve_right ex.1
  by_cases now : k = l.val+1
  · have ph := (ex.2.2.1 now).1
    rw [route,if_pos ⟨ph,cap.trans (ex.2.1.mpr now)⟩,if_pos now]
    change step _ _ (fill s v (copy (test.matches w))) = _
    rw [atSample now,move]
  rw [route,if_neg (fun h => now (ex.2.1.mp (cap.symm.trans h.2))),move,if_neg now]
  congr 1
  apply Machine.Seen.tick_eq
  · exact fun h => (ex.1 h).elim
  intro _ on
  have disabled : Machine.gate s w = s.captures := (ready s 0 w).resolve_right ex.1
  exact (now (ex.2.1.mp (disabled.symm.trans on))).elim

/-- Raw contact, newest first. Before it either future is possible. -/
def Sampled (l : Fin 256) (d : Bool) : List (BitVec 2) → Prop
  | [] => True
  | z :: g => Sampled l d g ∧ (g.length = l.val+1 → test.matches z = d)

theorem state (cert : Schedule l) (x) (ok : Sampled l d g) (u v) :
    exec l x (u :: v :: g) = fill (ref l x d g.length) u v := by
  induction g generalizing u v
  · rfl
  rename_i w g ih
  rw [exec,ih ok.1,List.length_cons,ref]
  exact advance (fixed cert ..) ok.2 u v

theorem waveform (cert : Schedule l) (x) (ok : Sampled l d g) :
    (exec l x g).pins = if 2 ≤ g.length ∧ g.length ≤ l.val+5 ∧ x then {enabled := 1} else {} := by
  obtain _|⟨u,g⟩ := g
  · rfl
  obtain _|⟨v,h⟩ := g
  · rfl
  rw [state cert x ok.1.1]
  change (ref l x d h.length).pins = _
  rw [(fixed cert ..).2.2.2.1]
  simp

theorem doneBy (cert : Schedule l) (x) (ok : Sampled l d g) (late : l.val+6 ≤ g.length) :
    Answer (exec l x g) d := by
  obtain _|⟨u,g⟩ := g
  · contradiction
  obtain _|⟨v,h⟩ := g
  · contradiction
  rw [state cert x ok.1.1]
  exact (fixed cert ..).2.2.2.2 (by simp at late; omega)

end Pinwheel.Collective.Seven.Route
