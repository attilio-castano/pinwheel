import Pinwheel.Collective.StrobeClear
import Pinwheel.Collective.RemotenessStrategy

/-! Composition contract for synchronous feedback. The update map may change
on every data strobe. A separate spacing makes clearing input-independent. -/
namespace Pinwheel.Collective.Strobe

open Program.StreamingReady Pipeline
open Feedback.Drain (Fell)
open Remoteness (Bits)

structure Chip (bus : Nat) where
  p : Program
  run : Execution bus p

def orbit (F : Nat → Bits V → Bits V) (x : Bits V) : Nat → Bits V
  | 0 => x
  | j+1 => F j (orbit F x j)

def hits (x : Nat → Bits V) (v : V) : Nat → Nat
  | 0 => 0
  | j+1 => hits x v j + (x (j+1) v).toNat

def startClear (t n : Nat) := t+8*n+8

def stop (t n w : Nat) := startClear t n+16*(n-w)+4

def Seen (node : V → Chip bus) (t : Nat) (x : Bits V) (g := veto) :=
  ∀ v d, d ≤ 4 → ((node v).run.state (t-d)).pins = showBit g (x v)

structure Train (g : Shape) (node : V → Chip bus) (t n : Nat)
    (pulse : Nat → Bits V → Bits V) (seed : Bits V) : Prop where
  launch : ∀ v, ∃ f, Launch g (node v).run f n ∧ f+lead (seed v) = t ∧
    Silent (node v).run (f+5) t g.sense
  quiet : ∀ v j, j < n → Silent (node v).run (t+8*j+1) (t+8*(j+1)) g.sense
  sample : ∀ j, j < n → ∀ x, Seen node (t+8*j) x g →
    ∀ v, contact (node v).run (t+8*j) g.sense = pulse j x v

structure Board (node : V → Chip bus) (t n : Nat)
    (pulse : Nat → Bits V → Bits V) (seed : Bits V) : Prop where
  launch : ∀ v, ∃ f, Launch veto (node v).run f n ∧ f+lead (seed v) = t ∧
    Silent (node v).run (f+5) t
  quiet : ∀ v j, j ≤ n → Silent (node v).run (t+8*j+1) (t+8*(j+1))
  blank : ∀ v, contact (node v).run (t+8*n) = false
  sample : ∀ j, j < n → ∀ x, Seen node (t+8*j) x →
    ∀ v, contact (node v).run (t+8*j) = pulse j x v
  flush : ∀ j, j ≤ n → (∀ v, Released (node v).run (startClear t n+16*j)) →
    ∀ v, contact (node v).run (startClear t n+16*j)
  between : ∀ v j, j < n → Silent (node v).run
    (startClear t n+16*j+1) (startClear t n+16*(j+1))
  endAt : ∀ v, Alignment.Final (node v).run (startClear t n)

variable {V : Type} {bus t f i j n k m : Nat}
variable {node : V → Chip bus} {pulse : Nat → Bits V → Bits V} {seed : Bits V}

def Loaded (node : V → Chip bus) (t n j : Nat) (x : Nat → Bits V) (g := veto) :=
  ∀ v, Stage g (node v).run (t+8*j) (n-hits x v j+1) (x j v)

theorem hits.le (x : Nat → Bits V) (v j) : hits x v j ≤ j := by
  induction j
  · exact Nat.le_refl _
  rename_i j ih; rw [hits]; cases x (j+1) v <;> simp <;> omega

theorem Loaded.seen {g : Shape} {x : Nat → Bits V} (ready : Loaded node t n j x g) :
    Seen node (t+8*j) (x j) g := by
  exact fun v => (ready v).output

theorem Train.loaded {g : Shape} (run : Train g node t n pulse seed) (le : j ≤ n) :
    Loaded node t n j (orbit pulse seed) g := by
  induction j
  · intro v; obtain ⟨_,start,align,silent⟩ := run.launch v; exact start.arm align silent
  rename_i j ih
  have here := ih (by omega)
  intro v
  have small : hits (orbit pulse seed) v j < n := Nat.lt_of_le_of_lt (hits.le _ _ _) le
  have active := (here v).armed
  rw [show n-hits (orbit pulse seed) v j+1 = n-(hits (orbit pulse seed) v j+1)+2 by omega] at active
  have quiet := run.quiet v j (by omega)
  rw [Nat.mul_succ, ← Nat.add_assoc] at quiet
  have next := active.advance quiet
  have mark : contact (node v).run (t+8*j) g.sense = orbit pulse seed (j+1) v := run.sample _ le _ here.seen v
  rw [mark] at next
  rw [hits, Nat.mul_succ, ← Nat.add_assoc]
  cases b : orbit pulse seed (j+1) v <;> rw [b] at next <;> simp at next ⊢ <;>
    first | exact next | rw [show n-hits (orbit pulse seed) v j+1 = n-(hits (orbit pulse seed) v j+1)+1+1 by omega]; exact next

theorem Board.loaded (run : Board node t n pulse seed) (le : j ≤ n) :
    Loaded node t n j (orbit pulse seed) := by
  have train : Train veto node t n pulse seed :=
    ⟨run.launch,fun v j lt => run.quiet v j (by omega),run.sample⟩
  exact train.loaded le

theorem Board.clean (run : Board node t n pulse seed) (le : j ≤ n+1) :
    ∀ v, Clean (node v).run (startClear t n) (n-hits (orbit pulse seed) v n) j := by
  induction j
  · intro v
    have off : Silent (node v).run (t+8*n) (startClear t n) := by
      intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl|gt
      · exact run.blank v
      exact run.quiet v n (Nat.le_refl _) _ gt (by unfold startClear at hi; omega)
    obtain ⟨active,line⟩ := ((run.loaded (Nat.le_refl _) v).armed.after off)
    exact Clean.start active line
  rename_i j ih
  have prev := ih (by omega)
  have strobe := run.flush j (by omega) (fun v => (prev v).openLine)
  intro v; exact (prev v).advance (run.endAt v) (strobe v) (fun lt => run.between v j (by omega))

theorem Board.time (run : Board node t n pulse seed) (v : V) :
    let endAt := stop t n (hits (orbit pulse seed) v n)
    Fell (node v).run endAt ∧ Resting (node v).run (endAt+1) := by
  exact (run.clean (Nat.le_refl _) v).finished (by omega)

theorem stop.injective (t n : Nat) {x y : Nat} (a : x ≤ n) (b : y ≤ n)
    (same : stop t n x = stop t n y) : x = y := by
  unfold stop at same; omega

end Pinwheel.Collective.Strobe
