import Pinwheel.Collective.TeamLine

/-! The short private pulses and one plan clock meet all the
hypotheses of the counter, including the final open tail. -/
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

structure Network (h : Execution bus p) (t : Nat) (u : Fin 256) (n q : Nat)
    (vs : List Volunteer) (base : BitVec 3 := 0) : Prop where
  live : Begin h u t n base
  size : 3 ≤ u.val
  grid : u.val = 3*q
  pins : ∃ x y, Linked h x y t ∧ Bus t u n q vs x ∧ Gate y t (period u) (u.val-1) n

theorem Network.scan (board : Network h t u n q vs base) :
    Scan h u t n (Full vs q) base := by
  obtain ⟨x,y,link,line,clock⟩ := board.pins
  have fit := board.size
  have dim := board.grid
  refine ⟨fit,board.live,?_,?_⟩
  · intro i lo hi
    exact Bool.eq_false_iff.mpr fun live =>
      clock.pre i (by omega) hi ((link.contact (by omega)).mp live).2
  intro i lt
  have after : t ≤ atPlan t u i := Nat.le_add_right _ _
  constructor
  · intro miss
    obtain ⟨j,no⟩ := not_forall.mp miss
    obtain ⟨role,empty⟩ := Classical.not_imp.mp no
    have low : atPlan t u i+1 ≤ slot t u i j+1 := by unfold slot; omega
    have high : slot t u i j+1+2 ≤ atPlan t u i+u.val := by unfold slot; omega
    refine ⟨slot t u i j+1,by omega,high,(link.contact (by omega)).mpr
      ⟨line.openAt dim role empty,?_⟩⟩
    exact clock.high i (Nat.le_of_lt lt) _ low (by unfold atPlan at high; omega)
  intro j lo hi openAt
  obtain ⟨a,b⟩ := (link.contact (i := j) (by omega)).mp openAt
  have bound : j < atPlan t u i + u.val := by
    apply Nat.lt_of_not_ge
    intro le
    apply clock.low i lt j _ _ b
    · unfold atPlan at le
      omega
    rw [Nat.mul_succ]
    unfold atPlan at hi
    omega
  exact ⟨fun yes => line.complete dim yes lo bound a,bound⟩

theorem Network.flush (board : Network h t u n q vs base) : Flush h u (atPlan t u n) := by
  obtain ⟨x,y,link,line,clock⟩ := board.pins
  have fit := board.size
  have high : t ≤ atPlan t u n := Nat.le_add_right _ _
  constructor
  · apply (link.contact (by omega)).mpr
    exact ⟨line.tail board.grid (by omega),
      clock.high n (Nat.le_refl _) _ (Nat.le_refl _) (by unfold atPlan; omega)⟩
  intro i lo
  refine (link.contact (by omega)).mpr ⟨line.tail board.grid (by omega),?_⟩
  apply clock.idle
  unfold atPlan stride at lo
  omega

theorem Network.count (board : Network h t u n q vs base) :
    Answer h t (atPlan t u n) u (hits (Full vs q) n) := by
  exact board.scan.count board.flush

end Pinwheel.Collective.Team
