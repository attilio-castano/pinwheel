import Pinwheel.Collective.TeamScan

/-! The first tail hit may move one tick. Every later one inherits
that same offset. Decode the number of successful plans. -/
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

def after (u : Fin 256) (e k : Nat) := e+stride u*k

def Answer (h : Execution bus p) (t e : Nat) (u : Fin 256) (k : Nat) :=
  ∃ d, d < 2 ∧ Alternate.Edge h t (after u e k + 4 + d)

def read (u : Fin 256) (e i : Nat) := (i-(e+4))/stride u

theorem finalHit (flush : Flush h u e) (ready : Waiting (outputMode base) h (e+d) (k+1) u)
    (first : contact h (e+d)) :
    Waiting (outputMode base) h (after u e k+d) 1 u ∧ contact h (after u e k+d) := by
  induction k generalizing d
  · simpa [after] using And.intro ready first
  rename_i k ih
  have wait := (fire ready first).1
  rw [show e+d+stride u = e+(d+stride u) by omega] at wait
  have next := ih wait (flush.rest _ (by omega))
  unfold after at *
  rw [Nat.mul_succ,show e+(stride u*k+stride u)+d = e+stride u*k+(d+stride u) by omega]
  exact next

theorem Scan.count (go : Scan h u t n z base) (flush : Flush h u (atPlan t u n)) :
    Answer h t (atPlan t u n) u (hits z n) := by
  obtain ⟨d,small,wait,first⟩ := flush.prepare go.remaining
  obtain ⟨ready,live⟩ := finalHit flush wait first
  have le : t ≤ after u (atPlan t u n) (hits z n) := by unfold after atPlan; omega
  obtain ⟨fell,_,rest⟩ := ready.finish (go.begin.last.later (by omega)) live
  apply Ordinal.publicEdge go.begin.last le
  refine ⟨d,small,?_,?_⟩
  · rwa [show after u (atPlan t u n) (hits z n)+4+d =
      after u (atPlan t u n) (hits z n)+d+4 by omega]
  rwa [show after u (atPlan t u n) (hits z n)+5+d =
    after u (atPlan t u n) (hits z n)+d+5 by omega]

theorem Answer.decode (result : Answer h t e u k) (edge : Alternate.Edge h t i) :
    read u e i = k ∧ (i-(e+4))%stride u < 2 := by
  obtain ⟨d,small,seen⟩ := result
  have fit : d < stride u := by unfold stride; omega
  rw [edge.unique seen,read,after]
  rw [show e+stride u*k+4+d-(e+4) = d+stride u*k by omega]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt fit,Nat.mod_eq_of_lt fit,Nat.zero_add]
  exact ⟨rfl,small⟩

end Pinwheel.Collective.Team
