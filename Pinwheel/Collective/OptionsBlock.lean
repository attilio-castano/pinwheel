import Pinwheel.Collective.OptionsTalk

/-! Either side can transmit a finite symbol at its fixed bit cost
and the remainder of the tree may depend on that symbol. -/
namespace Pinwheel.Collective.Options

open Classical Conversation Crossing

variable {A M R : Type} {d k n m : Nat} {speaker s : Bool}
variable {x y : A}

namespace Talk

def block (left : Bool) : Nat → (A → Nat) → (Nat → Talk A R) → Talk A R
  | 0, _, cont => cont 0
  | j+1, tag, cont =>
    .ask left (fun y => decide (tag y % 2 = 1))
      (block left j (fun y => tag y/2) (fun i => cont (2*i)))
      (block left j (fun y => tag y/2) (fun i => cont (2*i+1)))

variable {tag : A → Nat} {cont : Nat → Talk A R}

theorem block.cost (bound : ∀ i, (cont i).depth = k) :
    (block speaker d tag cont).depth = d+k := by
  induction d generalizing tag cont
  · rw [block,bound,Nat.zero_add]
  rename_i d ih
  rw [block,depth,ih (fun _ => bound _),ih (fun _ => bound _),Nat.max_self]
  omega

theorem block.read (size : tag (if speaker then x else y) < 2^d) :
    (block speaker d tag cont).run x y = (cont (tag (if speaker then x else y))).run x y := by
  induction d generalizing tag cont
  · rw [Nat.pow_zero] at size
    rw [block,show tag (if speaker then x else y) = 0 by omega]
  rename_i d ih
  rw [Nat.pow_succ] at size
  have small : tag (if speaker then x else y)/2 < 2^d :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr size
  rw [block,run]
  by_cases bit : tag (if speaker then x else y) % 2 = 1
  · rw [if_pos (decide_eq_true bit),ih small,show 2*(tag (if speaker then x else y)/2)+1 = tag (if speaker then x else y)
      by omega]
  rw [if_neg (mt of_decide_eq_true bit),ih small,show 2*(tag (if speaker then x else y)/2) = tag (if speaker then x else y)
    by omega]

theorem transmit (size : Few (fun _ : M => True) (2^d)) (seed : M) (speaker : Bool)
    (message : A → M) (tail : M → Talk A R) (fixed : ∀ m, (tail m).depth = k) :
    ∃ t : Talk A R, t.depth = d+k ∧
      ∀ x y, t.run x y = (tail (message (if speaker then x else y))).run x y := by
  obtain ⟨l,cap,all⟩ := size
  let encode := fun x => l.idxOf (message x)
  let after := fun j : Nat => tail (l[j]?.getD seed)
  refine ⟨block speaker d encode after,block.cost (fun _ => fixed _),?_⟩
  intro x y
  let a := if speaker then x else y
  have fit : encode a < l.length := List.idxOf_lt_length_iff.mpr (all _ trivial)
  rw [block.read (Nat.lt_of_lt_of_le fit cap)]
  unfold after
  rw [List.getElem?_eq_getElem fit]
  simp only [Option.getD_some]
  rw [show l[encode a] = message a from List.getElem_idxOf fit]

end Talk

end Pinwheel.Collective.Options
