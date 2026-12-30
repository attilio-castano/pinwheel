import Pinwheel.Collective.AlignmentRelay

/-! A row can spend its remaining credits on the idle high inputs. Earlier
completions keep their outputs released, including on each last fetch. -/
namespace Pinwheel.Collective.Alignment

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell)

variable {bus t n k j i f l : Nat} {p : Program} {h : Execution bus p}
variable {a b d e : Bool}

/-- No later start. Polls and release are allowed. -/
structure Final (h : Execution bus p) (t : Nat) : Prop where
  last : p.fetch 1 = some .halt
  openPin : p.idle = {}
  quiet : ∀ i, t ≤ i → (h.input i).command ≠ 3

/-- n+1 hits at stride eight, beginning with the contact at t.
After the drain only the lower bound on released samples is needed. -/
structure Spent (h : Execution bus p) (t n : Nat) : Prop where
  stop : Fell h (t+8*n+4)
  out : ∀ j i, t+8*j+4 ≤ i → i < t+8*j+10 → pin h i

theorem Final.later (endAt : Final h t) (after : t ≤ i) : Final h i := by
  exact ⟨endAt.last, endAt.openPin, fun j lo => endAt.quiet j (by omega)⟩

theorem fetchLast (live : (unit e).Live h t 0 1) (hit : (unit e).matchAt h t) :
    Drain.Fetch (h.state (t+4)) 1 := by
  have active := Drain.lastEnter live.1 live.2 hit
  change (unit e).live (h.state (t+3)) 7 0 ∧ (h.state (t+3)).pc = 0 at active
  exact Drain.lastHigh (h := h) (t := t+3) active.1 active.2 (show 6 < 7 by decide)

theorem Final.single (endAt : Final h t) (live : (unit e).Live h t 0 1)
    (hit : (unit e).matchAt h t) : Spent h t 0 := by
  have fetch := fetchLast live hit
  obtain ⟨off, idle⟩ := Drain.Fetch.done (h := h) (t := t+4) fetch endAt.last
  refine ⟨off, ?_⟩
  intro j i lo hi
  by_cases eq : i = t+4
  · rw [eq, pin, fetch.2.2]; rfl
  have rest := idleAfter idle.1 idle.2 (h := h) (t := t+4+1) (f := i)
    (fun k a _ => endAt.quiet k (by omega)) (by omega)
  rw [pin, rest.1, endAt.openPin]; rfl

theorem Final.spend (endAt : Final h t) (live : (unit e).Live h t 0 (n+1))
    (marks : ∀ j, j ≤ n → (unit e).matchAt h (t+8*j)) : Spent h t n := by
  induction n generalizing t
  · exact endAt.single live (marks 0 (by omega))
  rename_i n ih
  have first : Match h (unit e).guard t t := ⟨by omega, marks 0 (by omega), fun _ _ _ => by omega⟩
  have rest := ih (t := t+8) (endAt.later (by omega)) (live.next (by omega) first)
    (fun j hj => by rw [show t+8+8*j = t+8*(j+1) by omega]; exact marks (j+1) (by omega))
  refine ⟨by rw [show t+8*(n+1)+4 = t+8+8*n+4 by omega]; exact rest.stop, ?_⟩
  intro j i lo hi
  cases j
  · have out := live.output (by omega) first i (by omega) (show i < t+8+2 by omega)
    rw [pin, out, unit.wake, if_pos lo]; rfl
  rename_i j; exact rest.out j i (by omega) (by omega)

theorem runOut (endAt : Final h t)
    (live : (unit e).Live h t (offset l a) (n+1))
    (marks : ∀ j, j ≤ n → (unit e).matchAt h (t+8*j+offset l a)) :
    Spent h (t+offset l a) n := by
  have ready := live.until (by omega) (Nat.le_refl _)
  rw [Nat.sub_self] at ready
  apply (endAt.later (Nat.le_add_right t _)).spend ready
  intro j le; rw [show t+offset l a+8*j = t+8*j+offset l a by omega]; exact marks _ le

theorem Spent.signal (drained : Spent h (t+offset l a) n) (window : Range l)
    (live : (unit e).Live h t (offset l a) (n+1)) (j : Nat) : pin h (t+4+8*j) := by
  rcases window with ⟨lo,hi⟩
  cases a
  · cases j
    · have x := exposed (live.until (i := 2) (by omega) (show 2 ≤ l by omega))
      exact x.trans (decide_eq_true (by change 1 ≤ l-2 ∧ l-2 ≤ 6; omega))
    rename_i j; exact drained.out j _ (by change t+l+8*j+4 ≤ _; omega) (by change _ < t+l+8*j+10; omega)
  exact drained.out j _ (by change t+0+8*j+4 ≤ _; omega) (by change _ < t+0+8*j+10; omega)

end Pinwheel.Collective.Alignment
