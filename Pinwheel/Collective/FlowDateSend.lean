import Pinwheel.Collective.FlowDatePoll

/-! From a fetch after START to a complete date-gate pulse, its duration and the halt. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
variable {c v : BitVec 2} {stage : Phase}
variable {q d k e : Nat} {g : Nat → Nat → Prop} {l : List Nat}

structure Tail (p : Program) (z : BitVec 3) (r : Fin 256) : Prop where
  row : p.fetch 1 = some (emit z r)
  halt : p.fetch 2 = some .halt
  idle : p.idle = {}

structure Sends (h : Execution a p) (z : BitVec 3) (s t w : Nat) : Prop where
  before : Drives h 0 s t
  pulse : Drives h z t (t+w)
  busy : (h.state (t+w-1)).phase.busy
  after : Rest (h.state (t+w))

theorem send (boot : Boot c v h f) (tail : Tail p z r) (le : f+2 ≤ t)
    (hit : Sense c v h t) (miss : ∀ i, f+2 ≤ i → i < t → Sense c v h i = false) :
    Sends h z (f+1) (t+5) (r.val+4) := by
  obtain ⟨last,pre⟩ := boot.start.until le miss
  obtain ⟨cut,quiet⟩ := last.end hit
  obtain ⟨w,b,y⟩ := signal cut tail.row tail.halt tail.idle
  refine ⟨?_,w,?_,y⟩
  · intro i lo hi
    by_cases e : i = f+1
    · rw [e,boot.quiet]; rfl
    by_cases a : i < t
    · exact pre i (by omega) a
    exact quiet _ (by omega) hi
  rwa [show t+5+(r.val+4)-1=t+4+(r.val+4) by omega]

theorem Sends.observe (send : Sends h z s t n)
    (idle : p.idle = {}) (no : ∀ j ≥ t+n, (h.input j).command ≠ 3) (le : s ≤ i) :
    (h.state i).pins = if t ≤ i ∧ i < t+n then active z else {} := by
  split
  · exact send.pulse _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
  by_cases e : i < t
  · exact send.before _ le e
  exact silent send.after idle no (by omega)

theorem gate (boot : Boot 1 1 h f) (tail : Tail p z r) (arm : f+2 = s+d)
    (shape : r.val+4 = q+d) (u : 2*d < q)
    (wire : ∀ a, d ≤ a → a ≤ q*Date.mex l+2*d →
      (Sense 1 1 h (s+a) ↔ ¬Line.Low q d g a))
    (labels : Date.Labels l g) (margin : Date.Margin b e g)
    (cap : b+e*l.length ≤ d) :
    ∃ t, Sends h z (f+1) (s+d+5+t) (q+d) ∧ Date.Window q b e (Date.mex l) t := by
  have a := Nat.mul_le_mul_left e (Date.bound (l:=l))
  obtain ⟨t,o,m⟩ := Date.deliver u labels margin (by omega)
  refine ⟨t,?_,m⟩
  have x := m.2
  rw [show s+d+5+t=s+(d+t)+5 by omega,←shape]
  apply send boot tail (by omega)
  · exact (wire _ (by omega) (by omega)).mpr o.1.2
  intro i lo hi
  apply Bool.eq_false_iff.mpr
  intro y
  have z := (wire (i-s) (by omega) (by omega)).mp (by rwa [Nat.add_sub_of_le (by omega : s ≤ i)])
  exact o.2 _ (by omega : i-s < d+t) ⟨by omega,z⟩

end Pinwheel.Collective.Flow.Signal
