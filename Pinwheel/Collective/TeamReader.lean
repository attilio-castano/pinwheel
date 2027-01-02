import Pinwheel.Collective.TeamNetwork

/-! Checkpoints on one output of the counter give a second
answer without disturbing the count. -/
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

structure First (z : Line) (n j : Nat) : Prop where
  fit : j ≤ n
  yes : j < n → z j
  earlier : ∀ i, i < j → ¬ z i

def checkpoint (t : Nat) (u : Fin 256) (j : Nat) := probe u t + period u*j

def Selection (out : Execution bus p') (t : Nat) (u : Fin 256) (j : Nat) :=
  ∃ d, d < 2 ∧ Alternate.Edge out (probe u t) (checkpoint t u j+4+d)

structure Reader (h : Execution bus p) (out : Execution bus p')
    (t : Nat) (u : Fin 256) (n : Nat) (base : BitVec 3 := 0) : Prop where
  command : ∃ f, Launch Allocation.copy out f 0 ∧ f+6 = probe u t
  last : Alignment.Final out (probe u t)
  pins : ∃ v : Fin 3, ∃ lag x, base[v.val] = false ∧
    Linked out (quietPin h v lag) x (probe u t) ∧
    Gate x (probe u t) (period u) 2 n

theorem choose (z : Line) (n : Nat) : ∃ j, First z n j := by
  obtain ⟨j,on,least⟩ := Pooling.leastOf (fun i => i = n ∨ z i) n (.inl rfl)
  exact ⟨j,least n (.inl rfl),fun lt => on.resolve_left (Nat.ne_of_lt lt),
    fun i lt yes => (Nat.not_le_of_lt lt) (least i (.inr yes))⟩

theorem zero (miss : First z n n) : hits z n = 0 := by
  have none := miss.earlier
  clear miss
  induction n
  · rfl
  rename_i n ih
  rw [hits,ih (fun i lt => none i (by omega)),Pooling.bit,if_neg (none n (by omega))]

theorem point : checkpoint t u j = probe u (atPlan t u j) := by
  unfold checkpoint probe atPlan
  omega

theorem sentinel (go : Scan h u t n z base) (flush : Flush h u (atPlan t u n))
    (miss : First z n n) (v : Fin 3) (lag : Lag) :
    quietPin h v lag (checkpoint t u n+1) := by
  have ready := go.remaining
  rw [zero miss] at ready
  obtain ⟨d,small,wait,hit⟩ := flush.prepare ready
  obtain ⟨_,_,idle⟩ := wait.finish (go.begin.last.later (by unfold atPlan; omega)) hit
  have size := go.size
  rw [point]
  have := lag.prior (probe u (atPlan t u n)+1)
  unfold probe at *
  simp [quietPin,Lag.sees,output,idle (lag.tick (atPlan t u n + u.val + 3 + 1)) (by omega)]

theorem Reader.found (reader : Reader h out t u n base) (go : Scan h u t n z base)
    (flush : Flush h u (atPlan t u n)) (pick : First z n j) :
    contact out (checkpoint t u j+1) := by
  obtain ⟨v,lag,x,clear,link,clock⟩ := reader.pins
  apply (link.contact (by unfold checkpoint; omega)).mpr
  refine ⟨?_,clock.high _ pick.fit _ (Nat.le_refl _) (by unfold checkpoint; omega)⟩
  rcases Nat.eq_or_lt_of_le pick.fit with eq|lt
  · subst j
    exact sentinel go flush pick v lag
  rw [point]
  exact ((go.marks lt).check v lag clear _ (by omega) (by omega)).mpr (pick.yes lt)

end Pinwheel.Collective.Team
