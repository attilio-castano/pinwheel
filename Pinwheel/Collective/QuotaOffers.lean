import Pinwheel.Collective.QuotaRank
import Pinwheel.Collective.OptionsCodes

/-! Apply the bound to window quotas. Indexing a full compressed sheet gives an
upper bound even if the count predicate has no parity difference. -/
namespace Pinwheel.Collective.Quota

open Classical Conversation Crossing Formula

variable {X A : Type} {n m k r d : Nat} {q : Nat → Bool}

def bad (k m : Nat) := Formula.neg (every (usable m) k)

noncomputable def question (n k m : Nat) (q : Nat → Bool) :=
  ask (bad k m) n q

def small (n k m : Nat) := ((2^m+1)^k-1)^n

def full (n k m : Nat) := ((2^m+1)^k)^n

abbrev Word (n k m : Nat) := Fin n → Options.Row k m

def encode (x : Table n k m) : Word n k m := fun i b => Options.compress (x i b)

def decode (y : Word n k m) : Table n k m := fun i b => Options.restore (y i b)

theorem restore (q : Nat → Bool) (x y : Table n k m) :
    question n k m q x (decode (encode y)) ↔ question n k m q x y := by
  simp [question,ask,bad,Formula.neg,every,encode,decode,Options.compress.right]

theorem upper (n k m : Nat) (q : Nat → Bool) (s : Bool) :
    ∃ t, Solves (question n k m q) t ∧ t.depth = bits (full n k m) + s.toNat ∧ (s → Both t) := by
  have size : Whole (Word n k m) (full n k m) := ((Options.entry m).arrows k).arrows n
  obtain ⟨l,_,len,all⟩ := size
  let tag := fun y : Table n k m => l.idxOf (encode y)
  have fit (y) : tag y < l.length := List.idxOf_lt_length_iff.mpr (all _)
  let get := fun j : Nat => l[j]?.getD (fun _ _ => none)
  let answer := fun j x => decide (question n k m q x (decode (get j)))
  rw [← len]
  refine ⟨send s (bits l.length) tag answer,?_,send.length,?_⟩
  · intro y x
    have read : get (tag y) = encode y := by
      unfold get
      rw [List.getElem?_eq_getElem (fit y)]
      exact List.getElem_idxOf (fit y)
    have room := (Layers.room _ _).mp (Nat.le_refl (bits l.length))
    rw [send.read y x (Nat.lt_of_lt_of_le (fit y) room)]
    simp only [answer,decide_eq_true_eq,read,restore]
  intro yes
  rw [yes]
  exact send.common.also _ _

theorem offerPrice (m k : Nat) : Rated (bad k m) ⟨false,(2^m+1)^k-1+1⟩ := by
  rw [Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos _))]
  exact ((Formula.option m).unanimous k).neg

theorem bound (pos : 0 < n) (wide : 0 < k) (strong : Strong n q) (s : Bool)
    {t : Tree (Table n k m) (Table n k m)} (ok : Solves (question n k m q) t)
    (both : s → Both t) : bits (small n k m) + s.toNat ≤ t.depth := by
  have a := Nat.pow_pos (by decide : 0 < 2) (n := m)
  have b := Nat.pow_le_pow_right (Nat.succ_pos (2^m)) wide
  rw [Nat.pow_one] at b
  change 2^m+1 ≤ (2^m+1)^k at b
  exact lower (offerPrice m k) pos (by omega) ok strong s both

end Pinwheel.Collective.Quota
