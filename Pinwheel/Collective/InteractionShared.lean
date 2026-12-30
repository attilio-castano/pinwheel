import Pinwheel.Collective.InteractionGraph

/-! A cut still gives a bound when only d of the variables occur
on both sides. Hold all other variables at zero. The unit tests
force any assignment, even outside this slice, to agree on those d
variables. The other coordinates are forced by at least one side. -/
namespace Pinwheel.Collective.Interaction.Graph

open Compatibility Compatibility.Pair

variable {r v n d : Nat} {e : Edges r v} {team : Team r} {pick : Fin d → Fin v}

def Present (e : Edges r v) : Prop := ∀ j, ∃ i, (e i).1 = j ∨ (e i).2 = j
def Seen (e : Edges r v) (team : Team r) (pick : Fin d → Fin v) : Prop :=
  ∀ j side, ∃ i, team i = side ∧ ((e i).1 = pick j ∨ (e i).2 = pick j)

noncomputable def extend (pick : Fin d → Fin v) (x : Fin ((n+1)^d)) : Fin ((n+1)^v) :=
  rank n v fun j =>
    if h : ∃ c, pick c = j then digits n d x (Classical.choose h) else 0

theorem atPick (inj : Function.Injective pick) (x : Fin ((n+1)^d)) (j : Fin d) :
    digits n v (extend pick x) (pick j) = digits n d x j := by
  rw [extend, digits_rank]
  have im : ∃ c, pick c = pick j := ⟨j,rfl⟩
  rw [dif_pos im, inj (Classical.choose_spec im)]

def selected (l : Labels r ((n+1)^v) (Fin (n+1) × Fin (n+1))) (team : Team r)
    (x y z : Fin ((n+1)^v)) : Prop :=
  ∀ i, mix team (unit l x) (unit l y) i (l i z)

theorem pins (ok : Present e) (x z : Fin ((n+1)^v)) :
    selected (labels e n) team x x z ↔ z = x := by
  constructor
  · intro yes
    apply digits_injective n v
    funext j
    obtain ⟨i, test⟩ := ok j
    have eq : labels e n i z = labels e n i x := by
      simpa [mix, unit] using yes i
    rcases test with rfl | rfl
    · exact (Prod.mk.inj eq).1
    exact (Prod.mk.inj eq).2
  rintro rfl i
  simp [mix, unit]

theorem agrees (onBoth : Seen e team pick) (inj : Function.Injective pick)
    (x y : Fin ((n+1)^d)) (z : Fin ((n+1)^v))
    (ok : selected (labels e n) team (extend pick x) (extend pick y) z) : x = y := by
  apply digits_injective n d
  funext j
  have share (side : Bool) : digits n v z (pick j) =
      digits n v (if side then extend pick x else extend pick y) (pick j) := by
    obtain ⟨i, hi, test⟩ := onBoth j side
    have eq : labels e n i z = labels e n i (if side then extend pick x else extend pick y) := by
      cases side <;> simpa [mix, unit, hi] using ok i
    rcases test with u | v
    · rw [← u]; exact (Prod.mk.inj eq).1
    rw [← v]; exact (Prod.mk.inj eq).2
  rw [← atPick inj x, ← atPick inj y]
  exact (share true).symm.trans (share false)

theorem lower (ok : Present e) (onBoth : Seen e team pick)
    (inj : Function.Injective pick)
    {prog : Program r (Fin (n+1) × Fin (n+1) → Bool)}
    (works : ∀ x, eval prog x = Triangle.odd (join (labels e n) x)) :
    (n+1)^d ≤ prog.length := by
  let words (i : Fin ((n+1)^d)) := unit (labels e n) (extend pick i)
  apply cut prog team words words
  intro x y
  rw [works]
  have eq : join (labels e n) (mix team (words x) (words y)) = if x = y then 1 else 0 := by
    unfold join words
    split
    · subst y
      have one : (List.finRange ((n+1)^v)).count (extend pick x) = 1 := by
        rw [(List.nodup_finRange _).count, if_pos (List.mem_finRange _)]
      refine Eq.trans ?_ one
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro z _
      rw [decide_eq_true_eq, beq_iff_eq]
      exact pins ok _ _
    rename_i ne
    apply List.countP_eq_zero.mpr
    intro z _ h
    rw [decide_eq_true_eq] at h
    exact ne (agrees onBoth inj x y z h)
  rw [eq]
  by_cases same : x = y <;> simp [same, Triangle.odd]

end Pinwheel.Collective.Interaction.Graph
