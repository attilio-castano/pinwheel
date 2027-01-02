import Pinwheel.Collective.AlignmentTail

/-! One horizontal stream, the relay below it and their public contract. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell)

variable {bus t n k j i f l : Nat} {p : Program} {h : Execution bus p}
variable {a b d e : Bool}
variable {r : Program} {g : Execution bus r}
variable {u v x y z : Row}

/-- Supply a bit matrix row, with k surplus contacts after the trailing
mismatch. Passive release supplies arbitrarily many in positive polarity. -/
structure Send (x z : Row) (t n k l : Nat) (e : Bool) (u : Row) : Prop where
  offer : ∀ j, j < n → Offer x e (t+8*j) l (u j)
  strobe : ∀ j, j < n → Clock z (t+8*j+4)
  tail : ∀ j, j ≤ k → ∀ i, i = 0 ∨ i = l → x (t+8*n+8*j+i) = e
  sync : ∀ j, j ≤ k → z (t+8*n+4+8*j)

/-- Vertical interface including the tail. -/
structure Provides (y : Row) (t n : Nat) (v : Row) : Prop where
  bits : ∀ j, j < n → Vertical y (t+8*j) (v j)
  tail : ∀ j i, i ≤ 5 → y (t+8*n+8*j+i)

structure Start (h : Execution bus p) (t n : Nat) (e : Bool) : Prop where
  bound : 6 ≤ t
  fetch : p.fetch 0 = some (unit e).instruction
  command : (h.input (t-6)).command = 3
  allowed : (h.state (t-6)).canStart (h.input (t-6))
  length : (h.input (t-6)).startCount.toNat = n+1
  finish : Final h t

structure Linked (h : Execution bus p) (g : Execution bus r)
    (t n k l : Nat) (e : Bool) (u y : Row) : Prop where
  window : Range l
  worker : Start h t n e
  relay : Start g (t+4) n true
  wires : ∃ x z, Wired h x y ∧ Wired g (pin h) z ∧ Send x z t n k l e u

def credits (v : Row) (n j : Nat) := n-j+count v j+1

structure Before (h : Execution bus p) (g : Execution bus r)
    (t n l j : Nat) (e : Bool) (u v : Row) : Prop where
  worker : (unit e).Live h (t+8*j) (offset l (state u v j)) (credits v n j)
  relay : (unit true).Live g (t+8*j+4) 0 (credits (row u v) n j)

theorem Start.live (beginAt : Start h t n e) : (unit e).Live h t 0 (n+1) := by
  have now := Profile.start beginAt.fetch beginAt.command beginAt.allowed beginAt.length (by omega)
  have lo := beginAt.bound
  rwa [show t-6+(unit e).gap = t from show t-6+6 = t by omega] at now

theorem Linked.initial (run : Linked h g t n k l e u y) (v) :
    Before h g t n l 0 e u v := by
  exact ⟨run.worker.live, run.relay.live⟩

theorem credits.next (v : Row) (lt : j < n) :
    ∃ s, credits v n j = s+2 ∧ credits v n (j+1) = s+1+(v j).toNat := by
  refine ⟨n-(j+1)+count v j, ?_⟩
  unfold credits; rw [count]
  omega

theorem Linked.advance (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (before : Before h g t n l j e u v) (lt : j < n) :
    Before h g t n l (j+1) e u v ∧ Wave g (t+8*j+8) (row u v j) := by
  obtain ⟨x,z,worker,relay,send⟩ := run.wires
  have cellIn := worker.inputs (send.offer j lt) (up.bits j lt) run.window
  obtain ⟨c,pre,post⟩ := credits.next v lt
  obtain ⟨q,high,low⟩ := credits.next (row u v) lt
  obtain ⟨w,r⟩ := before
  rw [pre] at w; rw [high] at r
  have signal := cellIn.signal run.window w
  have gate := relay.strobe (send.strobe j lt) signal
  have out := gate.relay run.relay.finish.last r
  refine ⟨⟨?_,?_⟩, out.drive⟩
  · rw [post, state, show t+8*(j+1) = t+8*j+8 by omega]; exact cellIn.carry run.window w
  rw [low, show t+8*(j+1)+4 = t+8*j+4+8 by omega]; exact out.next

theorem Linked.before (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (le : j ≤ n) : Before h g t n l j e u v := by
  induction j
  · exact run.initial _
  rename_i j ih; exact (run.advance up (ih (by omega)) le).1

theorem Linked.wave (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (lt : j < n) : Wave g (t+8+8*j) (row u v j) := by
  rw [show t+8+8*j = t+8*j+8 by omega]
  exact (run.advance up (run.before up (by omega)) lt).2

theorem Send.endWork (send : Send x z t n k l e u)
    (up : Provides y t n v) (wire : Wired h x y) (window : Range l)
    (a j) (le : j ≤ k) : (unit e).matchAt h (t+8*n+8*j+offset l a) := by
  have choice : offset l a = 0 ∨ offset l a = l := by cases a <;> simp [offset]
  rw [wire.test, send.tail _ le _ choice, up.tail _ _ (offset.le _ window)]
  simp

theorem Linked.endWork (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (enough : count v n ≤ k) :
    Spent h (t+8*n+offset l (state u v n)) (count v n) ∧
    ∀ j, pin h (t+8*n+4+8*j) := by
  obtain ⟨x,z,worker,_,send⟩ := run.wires
  have now := (run.before up (Nat.le_refl n)).worker
  simp only [credits, Nat.sub_self, Nat.zero_add] at now
  have done := runOut (run.worker.finish.later (by omega)) now
    (fun j le => send.endWork up worker run.window _ _ (by omega))
  exact ⟨done, done.signal run.window now⟩

theorem Linked.endRelay (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (enough : count (row u v) n ≤ k) : Spent g (t+8*n+4) (count (row u v) n) := by
  obtain ⟨x,z,_,relay,send⟩ := run.wires
  have now := (run.before up (Nat.le_refl n)).relay
  simp only [credits, Nat.sub_self, Nat.zero_add] at now
  have le : count v n ≤ k := Nat.le_trans (by rw [difference]; omega) enough
  have signal := (run.endWork up le).2
  apply (run.relay.finish.later (by omega)).spend now
  intro j bound
  rw [relay.test, send.sync j (Nat.le_trans bound enough), signal j]; rfl

theorem Linked.chain (run : Linked h g t n k l e u y) (up : Provides y t n v)
    (enough : count (row u v) n ≤ k) : Provides (pin g) (t+8) n (row u v) := by
  constructor
  · intro j lt; exact (run.wave up lt).vertical
  intro j i le
  exact (run.endRelay up enough).out j _ (by omega) (by omega)

end Pinwheel.Collective.Alignment
