import Pinwheel.Collective.HistogramVoter
import Pinwheel.Collective.AlternateSupply

/-! Launch all programs on the same engine command edge. In the
gap before the first accepted TX bits both nets are already driven low. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}
variable {right last bit : Bool} {δ j : Nat} {bs : List Bool}
variable {voter : Voter a}

structure Delivery (v : Voter a) (right : Bool) (f t n : Nat) : Prop where
  lag : v.lag ≤ 1
  lead : f+3 ≤ t
  start : Alternate.Issue v.run (offer n right) f v.bits.length
  empty : ∀ i, f+1 < i → i+1 < t + v.lag → (v.run.state i).phase = .boundary →
    (v.run.state i).canReserve = false
  supply : ∃ l : Ledger v.run, l.Supplied (t+v.lag-1) (period n) [] v.bits

structure Counter (h : Execution a p) (v : BitVec 2) (f count : Nat) : Prop where
  cfg : Observer p
  row : p.fetch 0 = some (meter v).instruction
  start : (h.input f).command = 3
  allowed : (h.state f).canStart (h.input f)
  length : (h.input f).startCount.toNat = count

theorem Delivery.blocked (go : Delivery voter right f t n) :
    ∀ i, f+1 < i → i < t+voter.lag-1 → (voter.run.state i).phase = .boundary →
      (voter.run.state i).canReserve = false := by
  exact fun i lo hi => go.empty i lo (by omega)

theorem Delivery.parked (go : Delivery voter right f t n)
    (lo : f+2 ≤ i) (hi : i < t+voter.lag) :
    Span.Ready (voter.run.state i) (offer n right) voter.bits.length 0 ∧
    (voter.run.state i).pins = park right := by
  obtain ⟨ph,pc,len⟩ := go.start.fetch
  have pair := Span.prime (h := voter.run) (row := 0)
    ⟨ph,pc⟩ go.start.word len go.start.pos go.blocked lo (by omega)
  rwa [base] at pair

theorem Delivery.post (go : Delivery voter right f t n) : Posting voter right t n := by
  obtain ⟨l,service⟩ := go.supply
  have := go.lead
  obtain ⟨state,out⟩ := go.parked (i := t+voter.lag-1) (by omega) (by omega)
  refine ⟨go.lag,_,by omega,?_,out,l,?_,service⟩
  · simpa [Span.Next,Nat.ne_of_gt go.start.pos] using state
  exact (go.start.clean l go.blocked (by omega) (Nat.le_refl _)).1

theorem Counter.live (go : Counter h v f q) (pos : 0 < q)
    (lead : f+2 ≤ t) (miss : ∀ j, f+2 ≤ j → j < t → (meter v).matchAt h j = false) :
    Ready h v t 0 q := by
  have initial : Ready h v (f+2) 0 q :=
    Cycle.Profile.start go.row go.start go.allowed go.length pos
  have gap := (initial.delay pos (l := t-(f+2)) (fun i hi =>
    miss _ (by omega) (by omega))).1
  rwa [Nat.zero_sub,Nat.add_sub_of_le lead] at gap

end Pinwheel.Collective.Histogram
