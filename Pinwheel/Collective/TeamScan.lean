import Pinwheel.Collective.TeamWindow

/-! One complete checkpoint per plan. After its real windows the
detector has one credit plus the number of successes so far. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew
open Strobe hiding hits
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {base : BitVec 3}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}

def atPlan (t : Nat) (u : Fin 256) (i : Nat) := t + period u * i

structure Scan (h : Execution bus p) (u : Fin 256) (t n : Nat) (z : Line)
    (base : BitVec 3 := 0) : Prop where
  size : 3 ≤ u.val
  begin : Begin h u t n base
  before : Silent h (t-1) t
  test : ∀ i, i < n → Window h u (atPlan t u i) (z i)

structure Flush (h : Execution bus p) (u : Fin 256) (e : Nat) : Prop where
  core : contact h (e+1)
  rest : ∀ i, e+stride u ≤ i → contact h i

theorem atPlan.next : atPlan t u (j+1) = atPlan t u j + period u := by
  unfold atPlan
  rw [Nat.mul_succ,Nat.add_assoc]

theorem Scan.ready (go : Scan h u t n z base) (fit : j ≤ n) :
    Waiting (outputMode base) h (atPlan t u j) (n-j+hits z j+1) u := by
  induction j
  · simpa [atPlan,hits] using go.begin.wait.silent (Nat.sub_le _ _) go.before
  rename_i j ih
  have prior := ih (by omega)
  rw [show n-j+hits z j+1 = n-(j+1)+hits z j+2 by omega] at prior
  have step := ((go.test j fit).pay go.size prior).1
  rw [atPlan.next,hits]
  rwa [show n-(j+1)+(hits z j+Pooling.bit (z j))+1 =
    n-(j+1)+hits z j+1+Pooling.bit (z j) by omega]

theorem Scan.marks (go : Scan h u t n z base) (lt : j < n) :
    Mark h u (atPlan t u j) (z j) base := by
  have prior := go.ready (Nat.le_of_lt lt)
  rw [show n-j+hits z j+1 = n-(j+1)+hits z j+2 by omega] at prior
  exact ((go.test j lt).pay go.size prior).2

theorem Scan.remaining (go : Scan h u t n z base) :
    Waiting (outputMode base) h (atPlan t u n) (hits z n+1) u := by
  simpa using go.ready (Nat.le_refl n)

theorem Flush.prepare (flush : Flush h u e) (ready : Waiting (outputMode base) h e n u) :
    ∃ d, d < 2 ∧ Waiting (outputMode base) h (e+d) n u ∧ contact h (e+d) := by
  by_cases yes : contact h e
  · exact ⟨0,by decide,ready,yes⟩
  refine ⟨1,by decide,ready.silent (Nat.le_succ _) ?_,flush.core⟩
  intro i lo hi
  rw [show i = e by omega]
  exact Bool.eq_false_iff.mpr yes

end Pinwheel.Collective.Team
