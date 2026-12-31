import Pinwheel.Collective.MeterStream

/-! Exact pre-edge marker time, including a variable LOW and the last fetch. -/
namespace Pinwheel.Collective.Cadence

open Program.StreamingReady Pipeline Cycle Feedback
open Feedback.Drain (Fell Idle)
open Histogram (marker Silent)

variable {a f t i j k m n q δ : Nat} {p : Program} {h : Execution a p}
variable {d : Profile} {u v w : List Bool}

structure Edge (h : Execution a p) (f t : Nat) : Prop where
  stop : Fell h t
  before : Silent h f (t+1)
  rest : Idle p (h.state (t+1))

theorem Edge.signal (e : Edge h f t) (idle : p.idle.enabled[1] = true)
    (no : ∀ j, t < j → j < i → (h.input j).command ≠ 3) (lo : f ≤ i) :
    marker h i = true ↔ t < i := by
  by_cases before : i ≤ t
  · rw [e.before i lo (by omega)]
    simp [Nat.not_lt.mpr before]
  have off := idleAfter (h := h) e.rest.1 e.rest.2 no (by omega)
  rw [marker,off.1,idle]
  simp [Nat.lt_of_not_ge before]

/-- Contract for a silent suffix starting at PC 1. It can be just HALT. -/
def Tail (h : Execution a p) (q : Nat) :=
  ∀ t, Drain.Fetch (h.state t) 1 → Edge h t (t+q)

theorem haltTail (row : p.fetch 1 = some .halt) : Tail h 0 := by
  intro t fetch
  obtain ⟨fall,idle⟩ := fetch.done (h := h) (t := t) row
  refine ⟨fall,?_,idle⟩
  intro i lo hi
  rw [marker,show i=t by omega,fetch.2.2]
  rfl

theorem final (go : d.Live h t 0 1) (hit : d.matchAt h t) (row : Tail h q) :
    Edge h (t+2) (d.wake t + q) := by
  have done := row _ (go.lastFetch hit)
  refine ⟨done.stop,Silent.join ?_ done.before,done.rest⟩
  intro i lo hi
  rw [marker,go.finishPins ⟨Nat.le_refl _,hit,fun _ _ _ => by omega⟩ _ lo hi]
  rfl

theorem dense (go : d.Live h t 0 (n+1)) (row : Tail h q)
    (all : ∀ i, t ≤ i → d.matchAt h i) :
    Edge h (t+2) (d.wake (t+d.stride*n) + q) := by
  induction n generalizing t
  · rw [Nat.mul_zero,Nat.add_zero]
    exact final go (all t (Nat.le_refl _)) row
  rename_i n ih
  have start : Match h d.guard t t := ⟨Nat.le_refl _,all _ (Nat.le_refl _),fun _ _ _ => by omega⟩
  have step := go.next (by omega) start
  have next := ih step (fun i h => all i (by omega))
  rw [Nat.mul_succ,Nat.add_comm (d.stride*n),← Nat.add_assoc]
  refine ⟨next.stop,Histogram.Silent.join ?_ next.before,next.rest⟩
  intro i lo hi
  rw [marker,go.output (by omega) start _ lo hi]
  split <;> simp [held]

end Pinwheel.Collective.Cadence
