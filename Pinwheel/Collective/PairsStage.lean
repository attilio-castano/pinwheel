import Pinwheel.Collective.PairsBalanced

/-! A singleton per endpoint and a single shared bank for the
counterexample columns. Zero-pad the shorter choices. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {r : Nat → Context (Node d) G} {w t : Nat}
variable {m n : Nat} {p : Parts d h}

abbrev Group (d n : Nat) := Mark d ⊕ Word n

def pad (n : Nat) (w : Word m) : Word n :=
  fun i => if lt : i.val < m then w ⟨_,lt⟩ else false

def stage (n : Nat) (a : Fin m → Fin d) : Context (Node d) (Group d n)
  | some x, .inl y => x = y
  | none, .inl _ => False
  | none, .inr v => ∃ w : Word m, pad n w = v
  | some x, .inr v => ∃ w : Word m, pad n w = v ∧ ∃ i, x = (a i, w i)

theorem pad.inj {w v : Word m} (fit : m ≤ n) (same : pad n w = pad n v) : w = v := by
  funext i
  have on := i.isLt
  have eq := congrFun same (⟨i.val,by omega⟩ : Fin n)
  simpa [pad,on] using eq

theorem stage.safe (a : Fin m → Fin d) (fit : m ≤ n) : Safe (stage n a) := by
  intro s
  rintro (_|x) yes
  · apply byContradiction
    intro no
    have one (i) : ∃ e, ¬s (some (a i,e)) := not_forall.mp (fun both => no (Or.inr ⟨_,both⟩))
    obtain ⟨w,miss⟩ := axiomOfChoice one
    obtain ⟨_|y,on,edge⟩ := yes (.inr (pad n w)) ⟨w,rfl⟩
    · exact no (Or.inl on)
    obtain ⟨v,same,i,rfl⟩ := edge
    rw [pad.inj fit same] at on
    exact miss i on
  obtain ⟨_|y,on,edge⟩ := yes (.inl x) rfl
  · exact False.elim edge
  change y = x at edge
  exact edge ▸ on

theorem stage.fires (a : Fin m → Fin d) (i : Fin m) : Fires (stage n a) (a i) := by
  rintro (x|v) edge
  · exact False.elim edge
  obtain ⟨w,rfl⟩ := edge
  exact ⟨some (a i,w i),⟨_,rfl⟩,w,rfl,i,rfl⟩

def board (n : Nat) (p : Parts d h) (k : Nat) : Context (Node d) (Group d n) :=
  if on : k < h then stage n (p.item ⟨k,on⟩) else fun _ _ => False

theorem board.atStep (p : Parts d h) (j : Fin h) : board n p j.val = stage n (p.item j) := by
  simp [board,j.isLt]

theorem board.solves (fit : ∀ j, p.size j ≤ n) : Solves (board n p) h := by
  apply Pairs.solves
  · intro j lt; rw [board,dif_pos lt]; exact stage.safe _ (fit _)
  intro i
  obtain ⟨j,x,rfl⟩ := p.all i
  refine ⟨j.val,j.isLt,?_⟩
  rw [board.atStep]
  exact stage.fires _ _

end Pinwheel.Collective.Pairs
