import Pinwheel.Collective.TeamReader

/-! One more wait returns the ordinal of the first complete plan.
The tail provides a sentinel when every plan failed. -/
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
variable {vote : Volunteer} {vs : List Volunteer}
variable {p' : Program} {out : Execution bus p'}

theorem Reader.ready (reader : Reader h out t u n base) (go : Scan h u t n z base)
    (fit : j ≤ n) (bad : ∀ i, i < j → ¬ z i) :
    Waiting Allocation.copy out (checkpoint t u j) 1 := by
  obtain ⟨v,lag,x,clear,link,clock⟩ := reader.pins
  induction j
  · obtain ⟨f,launch,eq⟩ := reader.command
    unfold checkpoint
    rw [Nat.mul_zero,Nat.add_zero]
    apply launch.begin.1.silent (by omega)
    intro i lo hi
    exact Bool.eq_false_iff.mpr fun event =>
      clock.pre i (by omega) hi ((link.contact (by omega)).mp event).2
  rename_i j ih
  have prior := ih (by omega) (fun i lt => bad i (by omega))
  rw [show checkpoint t u (j+1) = probe u t + period u*(j+1) from rfl]
  apply prior.silent (by unfold checkpoint; rw [Nat.mul_succ]; omega)
  intro i lo hi
  have first : probe u t ≤ checkpoint t u j := Nat.le_add_right _ _
  apply Bool.eq_false_iff.mpr
  intro event
  obtain ⟨a,b⟩ := (link.contact (by omega)).mp event
  by_cases early : i < checkpoint t u j+3
  · rw [point] at early lo
    exact bad j (Nat.lt_succ_self _) (((go.marks fit).check v lag clear _ lo early).mp a)
  exact clock.low j fit i (by unfold checkpoint at early; omega) hi b

theorem Reader.select (reader : Reader h out t u n base) (go : Scan h u t n z base)
    (flush : Flush h u (atPlan t u n)) (pick : First z n j) :
    Selection out t u j := by
  have prior := reader.ready go pick.fit pick.earlier
  have le : probe u t ≤ checkpoint t u j := Nat.le_add_right _ _
  have late := reader.found go flush pick
  apply Ordinal.publicEdge reader.last le
  by_cases on : contact out (checkpoint t u j)
  · obtain ⟨edge,_,rest⟩ := prior.finish (reader.last.later le) on
    exact ⟨0,by decide,edge,rest⟩
  have step := prior.silent (Nat.le_succ _) (fun i a b => by
    rw [show i = checkpoint t u j by omega]
    exact Bool.eq_false_iff.mpr on)
  obtain ⟨edge,_,rest⟩ := step.finish (reader.last.later (by omega)) late
  refine ⟨1,by decide,?_,?_⟩
  · rwa [show checkpoint t u j+4+1 = checkpoint t u j+1+4 by omega]
  rwa [show checkpoint t u j+5+1 = checkpoint t u j+1+5 by omega]

theorem Selection.read (answer : Selection out t u j)
    (edge : Alternate.Edge out (probe u t) i) :
    (i-(probe u t+4))/period u = j ∧ (i-(probe u t+4))%period u < 2 := by
  obtain ⟨d,small,seen⟩ := answer
  have fit : d < period u := by unfold period; omega
  rw [edge.unique seen,checkpoint]
  rw [show probe u t+period u*j+4+d-(probe u t+4) = d+period u*j by omega]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt fit,Nat.mod_eq_of_lt fit,Nat.zero_add]
  exact ⟨rfl,small⟩

theorem Network.response (board : Network h t u n q vs base) (reader : Reader h out t u n base) :
    Answer h t (atPlan t u n) u (hits (Full vs q) n) ∧
    (∀ i, i < n → Mark h u (atPlan t u i) (Full vs q i) base) ∧
    ∃ j, First (Full vs q) n j ∧ Selection out t u j := by
  obtain ⟨j,first⟩ := choose (Full vs q) n
  exact ⟨board.count,fun _ lt => board.scan.marks lt,
    j,first,reader.select board.scan board.flush first⟩

end Pinwheel.Collective.Team
