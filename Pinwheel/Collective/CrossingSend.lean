import Pinwheel.Collective.CrossingTrim

/-! The matching conversation. The sender transmits a fixed length index
in bits, least significant first. A public answer costs one final reply. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}
open Layers

variable {A B : Type} {u : Tree A B} {s : Bool}

def finish (publicBit : Bool) (answer : A → Bool) : Tree A B :=
  if publicBit then
    .ask answer (.finish fun _ => false) (.finish fun _ => true)
  else .finish answer

def send (publicBit : Bool) : Nat → (B → Nat) → (Nat → A → Bool) → Tree A B
  | 0, _, f => finish publicBit (f 0)
  | d+1, tag, f =>
    .reply (fun y => decide (tag y % 2 = 1))
      (send publicBit d (fun y => tag y/2) (fun j => f (2*j)))
      (send publicBit d (fun y => tag y/2) (fun j => f (2*j+1)))

variable {tag : B → Nat} {f : Nat → A → Bool}

theorem send.length : (send s d tag f).depth = d+s.toNat := by
  induction d generalizing tag f
  · cases s <;> rfl
  rename_i d ih; rw [send, Tree.depth, ih, ih, Nat.max_self]; omega

theorem send.common : Public (send true d tag f) := by
  induction d generalizing tag f
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  rename_i d ih; exact ⟨ih,ih⟩

theorem send.read (y : B) (x : A) (room : tag y < 2^d) :
    (send s d tag f).read y x = f (tag y) x := by
  induction d generalizing tag f
  · rw [Nat.pow_zero] at room; rw [send, show tag y = 0 by omega]
    cases s <;> simp [finish,Tree.read]
  rename_i d ih; rw [Nat.pow_succ] at room
  have less : tag y/2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr room
  rw [send, Tree.read]; split
  · rw [ih less, show 2*(tag y/2)+1 = tag y by simp_all; omega]
  rw [ih less, show 2*(tag y/2) = tag y by simp_all; omega]

def bits (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

namespace Layers

def Book (g : Layers n) (u : List g.Offer) :=
  u.Nodup ∧ ∀ a, a ∈ u ↔ g.Core a

variable {g : Layers n} {l : List g.Offer}

theorem room (m d : Nat) : bits m ≤ d ↔ m ≤ 2^d := by
  unfold bits; split
  · have := Nat.pow_pos (by decide : 0 < 2) (n := d); omega
  rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]; omega

theorem extra {m d : Nat} (many : 1 < m) (fit : 2*m ≤ 2^d+1) : bits m+1 ≤ d := by
  cases d
  · simp at fit; omega
  rename_i d; rw [Nat.pow_succ] at fit; apply Nat.succ_le_succ; rw [room]; omega

theorem Book.protocol (book : g.Book l) (s : Bool) : ∃ t : g.Dialog,
    g.Solves t ∧ t.depth = bits l.length+s.toNat ∧ (s → Public t) := by
  let tag := fun y => l.idxOf (g.prune y)
  have fit (y) : tag y < l.length := List.idxOf_lt_length_iff.mpr ((book.2 _).mpr (prunedCore _))
  let decode := fun j : Nat => l[j]?.getD g.zero
  let f := fun j x => decide (g.succeeds x (decode j))
  refine ⟨send s (bits l.length) tag f,?_,send.length,fun eq => by rw [eq]; exact send.common⟩
  intro y x
  have eq : decode (tag y) = g.prune y := by
    unfold decode; rw [List.getElem?_eq_getElem (fit y)]; exact List.getElem_idxOf (fit y)
  have size := (room _ _).mp (Nat.le_refl (bits l.length))
  rw [send.read y x (Nat.lt_of_lt_of_le (fit y) size)]
  unfold f; rw [eq, decide_eq_true_eq]
  exact ⟨fun h => ((answer _ _).mp h.symm).symm,fun h => ((answer _ _).mpr h.symm).symm⟩

theorem Book.optimal {z : Layers m} {u : List (z.via n).Offer}
    (book : (z.via n).Book u) (many : 1 < u.length) (s : Bool) :
    (∃ t : (z.via n).Dialog, (z.via n).Solves t ∧ t.depth = bits u.length+s.toNat ∧ (s → Public t)) ∧
    ∀ t : (z.via n).Dialog, (z.via n).Solves t → (s → Public t) →
      bits u.length+s.toNat ≤ t.depth := by
  refine ⟨book.protocol s,?_⟩; intro t good endAt
  have core : ∀ x ∈ u, (z.via n).Core x := fun x => (book.2 x).mp
  cases s
  · exact (room _ _).mpr (good.binary book.1 core)
  exact extra many (good.joint book.1 core (endAt rfl))

end Layers

end Pinwheel.Collective.Crossing
