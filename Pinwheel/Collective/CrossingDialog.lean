import Pinwheel.Collective.CrossingRank

/-! Rank for private and public answers. A leaf of a public-answer
tree has a single value, even if the requester knows its own table. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}
open Layers

variable {A B : Type} {u : Tree A B} {s : Bool}

def constant (f : A → Bool) := ∀ a a', f a = f a'

def Public : Tree A B → Prop
  | .finish a => constant a
  | .ask _ l r | .reply _ l r => Public l ∧ Public r

noncomputable def rows (s : Bool) : Tree A B → List (A → Bool)
  | .finish f => if ∃ a, f a = s then [fun a => f a == s] else []
  | .ask send l r =>
      (rows s l).map (Span.mask (fun a => !send a)) ++ (rows s r).map (Span.mask send)
  | .reply _ l r => rows s l ++ rows s r

theorem rows.read (u : Tree A B) (b : B) :
    Span (rows s u) (fun a => u.read b a == s) := by
  induction u
  · rename_i f; rw [rows]
    split
    · exact .row (List.mem_cons_self ..)
    rename_i no
    have empty : (fun a => f a == s) = fun _ => false := by funext a; simp at no; simp [no]
    simpa only [Tree.read, empty] using (show Span ([] : List (A → Bool)) (fun _ => false) from .zero)
  · rename_i send l r a c
    have pick : (fun x => (Tree.ask send l r).read b x == s) =
      add (Span.mask (fun x => !send x) (fun x => l.read b x == s))
          (Span.mask send (fun x => r.read b x == s)) := by
      funext x; cases h : send x <;> simp [Tree.read,Span.mask,add,h]
    rw [pick, rows]
    exact .sum ((a.masked _).enlarge (List.subset_append_left _ _)) ((c.masked _).enlarge (List.subset_append_right _ _))
  rename_i send l r a c; rw [rows]
  cases h : send b
  · simpa only [Tree.read, h, Bool.false_eq_true, if_false] using a.enlarge (List.subset_append_left _ (rows s r))
  simpa only [Tree.read,h,if_true] using c.enlarge (List.subset_append_right (rows s l) _)

theorem rows.bound (s : Bool) (u : Tree A B) : (rows s u).length ≤ u.basis.length := by
  induction u
  · simp only [rows, Tree.basis]; split <;> simp
  all_goals simp only [rows,Tree.basis,List.length_append,List.length_map]; omega

theorem rows.join (h : Public u) :
    (rows true u).length+(rows false u).length ≤ u.basis.length := by
  induction u
  · rename_i f; rw [Public] at h; simp only [rows,Tree.basis]
    split
    · rename_i yes; obtain ⟨a,eq⟩ := yes
      rw [if_neg (by rintro ⟨b,no⟩; have := h a b; simp [eq,no] at this)]; simp
    split <;> simp
  all_goals rename_i send l r ih jh; rw [Public] at h; have left := ih h.1; have right := jh h.2
  all_goals simp only [rows,Tree.basis,List.length_append,List.length_map]; omega

namespace Layers

abbrev Dialog (g : Layers n) := Tree g.Offer g.Offer

def Solves (g : Layers n) (u : g.Dialog) :=
  ∀ y x, u.read y x = true ↔ g.succeeds x y

variable {g : Layers m} {t : (g.via n).Dialog} {l : List (g.via n).Offer}

theorem Solves.no (ok : (g.via n).Solves t)
    (unique : l.Nodup) (core : ∀ x ∈ l, (g.via n).Core x) :
    l.length ≤ (rows false t).length := by
  apply rankNo _ unique core
  intro y; apply In.col (rows.read t y); intro x; rw [← ok y x]; simp

theorem Solves.yes (ok : (g.via n).Solves t)
    (unique : l.Nodup) (core : ∀ x ∈ l, (g.via n).Core x) :
    l.length ≤ (rows true t).length+1 := by
  apply positive _ unique core
  intro y; apply In.col (rows.read t y); intro x; simpa using ok y x

theorem Solves.binary (ok : (g.via n).Solves t)
    (unique : l.Nodup) (core : ∀ x ∈ l, (g.via n).Core x) :
    l.length ≤ 2^t.depth := by
  exact Nat.le_trans (ok.no unique core) (Nat.le_trans (rows.bound _ _) t.size)

theorem Solves.joint (ok : (g.via n).Solves t)
    (unique : l.Nodup) (core : ∀ x ∈ l, (g.via n).Core x) (shared : Public t) :
    2*l.length ≤ 2^t.depth+1 := by
  have y := ok.yes unique core; have z := ok.no unique core
  have bound := Nat.le_trans (rows.join shared) t.size; omega

end Layers

end Pinwheel.Collective.Crossing
