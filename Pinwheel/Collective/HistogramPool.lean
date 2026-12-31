import Pinwheel.Collective.HistogramLaunch

/-! Intersect all members' release windows. For each bin the only
start times that matter are the first and the last within each pool. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}
variable {right last bit : Bool} {δ j : Nat} {bs : List Bool}
variable {voter : Voter a}
variable {I J : Type} {party : I → Voter a} {others : J → Voter a}

def yes (x : Slot) (right : Bool) := if right then x.2 else x.1
def low (σ : Skew) (right : Bool) := if right then σ.b₀ else σ.a₀
def high (σ : Skew) (right : Bool) := if right then σ.b₁ else σ.a₁

def window (n : Nat) (σ : Skew) (x : Slot) (right : Bool) (i : Nat) :=
  if right then wireB n σ x i else wireA n σ x i

structure Pool (party : I → Voter a) (right : Bool) (f t n : Nat)
    (σ : Skew) (xs : List Slot) : Prop where
  delivery : ∀ m, Delivery (party m) right f t n
  length : ∀ m, (party m).bits.length = xs.length
  census : ∀ j (hj : j < xs.length), yes xs[j] right = true ↔
    ∀ m, (party m).bits[j]'(by rw [length]; exact hj) = true
  early : ∃ m, (party m).lag = low σ right
  late : ∃ m, (party m).lag = high σ right
  between : ∀ m, low σ right ≤ (party m).lag ∧ (party m).lag ≤ high σ right

theorem Pool.posts (g : Pool party right f t n σ xs) (m : I) :
    Posting (party m) right t n := (g.delivery m).post

theorem Pool.intersection (g : Pool party right f t n σ xs) (i : Nat) :
    (∀ m, aperture n right (party m).lag i) ↔
      (if right then splitAt n right else 0) + high σ right ≤ i ∧
      i < (if right then period n - 1 else splitAt n right) + low σ right := by
  constructor
  · intro all
    obtain ⟨b,hb⟩ := g.early
    obtain ⟨e,he⟩ := g.late
    rw [← hb,← he]
    exact ⟨(all e).1,(all b).2⟩
  intro active m
  have := g.between m
  unfold aperture
  omega

theorem Pool.resolved (size : Scale n) (g : Pool party right f t n σ xs)
    (hj : j < xs.length) (hi : i < period n) :
    (∀ m, (party m).openAt (t+period n*j+i) = true) ↔
      window n σ xs[j] right i = true := by
  unfold Voter.openAt
  simp only [fun m => ((g.posts m).sent size |>.pulse j
    (by rw [g.length]; exact hj) i hi).2.2,forall_and,← g.census j hj,g.intersection]
  cases right <;> simp only [window,ite_true,Bool.false_eq_true,ite_false,yes,high,low,
    wireA,wireB,Bool.and_eq_true,decide_eq_true_iff]
  all_goals simp [riseB,fallA,fallB,splitAt,period,Nat.sub_sub]

theorem Pool.finished (size : Scale n) (g : Pool party false f t n σ xs)
    (ends : ∀ m, Finishes (party m) t n) (lo : origin t n xs.length ≤ i) :
    (∀ m, (party m).openAt i = true) ↔ origin t n xs.length + σ.a₁ ≤ i := by
  simp only [fun m => (g.posts m).rest size (ends m) (i := i)
    (by rw [g.length]; exact lo),g.length]
  constructor
  · intro all
    obtain ⟨m,eq⟩ := g.late
    change (party m).lag = σ.a₁ at eq
    rw [← eq]
    exact all m
  intro lower m
  exact Nat.le_trans (Nat.add_le_add_left (g.between m).2 _) lower

def leading (v : Voter a) (others : J → Voter a) : Option J → Voter a
  | none => v
  | some m => others m

theorem Pool.finishB (size : Scale n) (g : Pool (leading voter others) true f t n σ xs)
    (ends : ∀ m, Finishes (others m) t n) (lo : origin t n xs.length + 1 ≤ i) :
    ∀ m, (others m).openAt i = true := by
  intro m
  have step : Posting (others m) true t n := g.posts (some m)
  have len : (others m).bits.length = xs.length := g.length (some m)
  have := step.lag
  exact (step.rest size (ends m) (by rw [len]; omega)).mpr (by rw [len]; omega)

end Pinwheel.Collective.Histogram
