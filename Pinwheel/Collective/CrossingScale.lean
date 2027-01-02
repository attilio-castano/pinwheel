import Pinwheel.Collective.CrossingCount

/-! The crossing experiment. A lower bound from dense tables already
requires all 5,760 private bits in the worst case. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}

namespace Layers

variable {g : Layers n} {x y z : g.Offer} {i : Fin n}

def lossBound : {n : Nat} → Layers n → Nat
  | _, .init _ => 1
  | _, @via m g n => lossBound g * safe m n

def rings (m n : Nat) : Nat → Layers m
  | 0 => .init m
  | d+1 => ((rings m n d).via n).via m

def test := rings 15 16 12

theorem allActive (g : Layers n) :
    Many (fun x => g.Tight x (fun _ => True)) g.lossBound := by
  induction g
  · change Many (fun _ : Unit => True) 1; exact ⟨[()],by simp,by simp,by simp⟩
  rename_i m g n ih; obtain ⟨l,ok,room,h⟩ := ih
  obtain ⟨w,clean,below,good⟩ := plenty m n
  rw [lossBound]
  refine ⟨grid l w,grid.unique ok clean,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul room below) (Nat.le_of_eq (grid.length l w).symm)
  rintro ⟨a,r⟩ mem; obtain ⟨inL,inW⟩ := grid.mem.mp mem
  obtain ⟨arrive,leave⟩ := good r inW
  have eq : source r = fun _ => True := funext fun j => propext (iff_true_intro (leave j))
  exact ⟨(funext fun i => propext (iff_true_intro (arrive i))).symm,eq.symm ▸ h _ inL⟩

theorem Book.bounds {u : List g.Offer} (book : g.Book u) :
    g.lossBound ≤ u.length ∧ u.length ≤ 2^g.edges := by
  obtain ⟨v,nodup,large,full⟩ := g.allActive
  obtain ⟨w,_,size,all⟩ := g.tables; rw [← size]
  exact ⟨Nat.le_trans large (nodup.length_le_of_subset (fun {x} mem => (book.2 x).mpr ⟨_,full x mem⟩)),
    book.1.length_le_of_subset (fun {_} _ => all _)⟩

set_option exponentiation.threshold 6000 in
theorem scale : test.edges = 5760 ∧ 2^5759 < test.lossBound := by
  decide +kernel

set_option exponentiation.threshold 6000 in
theorem saturated {u : List test.Offer} (ok : test.Book u) :
    1 < u.length ∧ bits u.length = 5760 := by
  obtain ⟨lo,hi⟩ := ok.bounds; rw [scale.1] at hi
  have wide := Nat.lt_of_lt_of_le scale.2 lo
  have more : 1 ≤ 2^5759 := Nat.pow_pos (by decide)
  refine ⟨Nat.lt_of_le_of_lt more wide, Nat.le_antisymm ((room _ _).mpr hi) ?_⟩
  apply Nat.le_of_not_gt; intro lt
  exact Nat.not_le_of_lt wide ((room u.length 5759).mp (Nat.le_of_lt_succ lt))

theorem cost (s : Bool) :
    (∃ t : test.Dialog, test.Solves t ∧ t.depth = 5760+s.toNat ∧ (s → Public t)) ∧
    ∀ t : test.Dialog, test.Solves t → (s → Public t) → 5760+s.toNat ≤ t.depth := by
  obtain ⟨u,book,_⟩ := test.catalogue
  obtain ⟨many,eq⟩ := saturated book
  rw [← eq]
  exact Book.optimal (z := (rings 15 16 11).via 16) (n := 15) book many s

end Layers

end Pinwheel.Collective.Crossing
