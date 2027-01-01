import Pinwheel.Collective.DispatchColumn

/-! One permanent cover, a reusable port per vehicle and one private desk per
publication or job. No forwarding between desks. -/
namespace Pinwheel.Collective.Dispatch

inductive Port (n : Nat)
  | car (v : Fin n)
  | desk (j : Nat)
  | cover
  deriving DecidableEq, Repr

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

def ports (n t : Nat) : List (Port n) :=
  cover :: (List.finRange n).map car ++ (List.range t).map desk

def shield : Field (Port n)
  | cover => true
  | _ => false

def initial (b : Pool n) : Field (Port n)
  | car v => b v
  | _ => true

def free (l : Field (Port n)) : Pool n := fun v => l (car v)

structure Ready (g : List (Port n)) (l : Field (Port n)) (t m : Nat) : Prop where
  cover_mem : cover ∈ g
  vehicles : ∀ v, car v ∈ g
  desks : ∀ k < m, desk (t+k) ∈ g ∧ l (desk (t+k)) = true

def office (t : Nat) (roles : Fin n → Role) : Port n → Role
  | car v => roles v
  | desk j => if j = t then .bid else .idle
  | cover => .idle

variable {roles : Fin n → Role} {row : Round (Port n)}

theorem setup : Opportunity.Start (ports n t) shield (initial b) ∧
    Ready (ports n t) (initial b) 0 t := by
  refine ⟨⟨⟨cover,by simp [ports],rfl⟩,?_⟩,⟨by simp [ports],?_,?_⟩⟩
  · intro i _ h
    cases i <;> simp_all [shield,initial]
  · intro v
    simp [ports]
  intro k m
  simp [ports,initial,m]

theorem Ready.first (z : Ready g l t (m+1)) (e : row.role = office t roles) :
    candidate g l row (desk t) := by
  have h : desk t ∈ g ∧ l (desk t) = true := z.desks 0 (Nat.succ_pos _)
  exact ⟨h.1,by simp [bids,e,office],h.2⟩

theorem Ready.advance (z : Ready g l t (m+1)) (e : row.role = office t roles) :
    Ready g (after g l row) (t+1) m := by
  refine ⟨z.cover_mem,z.vehicles,?_⟩
  intro k lt
  have h := z.desks (k+1) (by omega)
  rw [show t+1+k = t+(k+1) by omega]
  exact ⟨h.1,by simp [after,h.2,remains,bids,e,office,
    Opportunity.allows]⟩

theorem Ready.shorten (z : Ready g l t m) (e : k ≤ m) : Ready g l t k := by
  exact ⟨z.cover_mem,z.vehicles,fun _ h => z.desks _ (Nat.lt_of_lt_of_le h e)⟩

def number (F : Format n s) (x : Matrix n s) (p : Offer s) (j : Nat) : Port n → Nat
  | car v => F.bid v (x v j)
  | _ => F.fallback p

def contest (t : Nat) (F : Format n s) (x : Matrix n s) (p : Offer s) (j : Nat) :
    Round (Port n) :=
  ⟨columns F.width (fun i => Listen.encode F.width (number F x p j i)),
    office t (fun _ => .bid)⟩

theorem Good.small (h : Good F) : number F x p j z + 1 < 2^F.width := by
  cases z
  · exact h.bid_fit _ _
  · exact h.fallback_fit _
  exact h.fallback_fit _

theorem contest_size : (contest t F x p j).bits.length = F.width := by
  simp [contest,columns]

theorem Good.label_eq (h : Good F) : label (contest t F x p j).bits z = number F x p j z := by
  simp only [label,contest,projection (w:=fun i => Listen.encode F.width (number F x p j i))
    (i:=z) (binary_length _ _)]
  exact binary_value (Nat.lt_of_succ_lt h.small)

theorem Good.legal (h : Good F) (m : cover ∈ g) : Legal g shield (contest t F x p j) := by
  refine ⟨⟨cover,m,rfl⟩,?_,?_,?_⟩
  · intro i _ e
    cases i <;> simp_all [shield,contest,office]
  · intro i _ _
    apply has_zero
    rw [h.label_eq,contest_size]
    exact h.small
  intro i _ mask e
  cases i <;> simp [contest,office] at e
  split at e <;> contradiction

theorem Ready.bidder (m : Ready g l t (k+1)) (e : free l v = true) :
    candidate g l (contest t F x p j) (car v) := by
  exact ⟨m.vehicles v,by simp [bids,contest,office],e⟩

theorem Ready.reserve (m : Ready g l t (k+1)) :
    candidate g l (contest t F x p j) (desk t) := by
  exact m.first (roles:=fun _ => .bid) rfl

theorem either_live (c : candidate g l (contest t F x p j) z) :
    z = desk t ∨ ∃ v, z = car v ∧ free l v = true := by
  have e := c.2.1
  cases z
  · exact .inr ⟨_,rfl,c.2.2⟩
  · rename_i y
    by_cases h : y = t
    · exact .inl (by rw [h])
    simp [bids,contest,office,h] at e
  simp [bids,contest,office] at e

end Pinwheel.Collective.Dispatch
