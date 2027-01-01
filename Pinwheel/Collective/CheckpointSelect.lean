import Pinwheel.Collective.CheckpointLimit

/-! A single final early contact. The value at that very contact is immaterial. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field)
open Listen (hits bits basis)

variable {α : Type} {g : List α} {i j : α} {a h : Field α} {xs : List (Field α)}
  {v : Test} {vs : List Test} {bs cs : List Bool} {b : Bool} {n d : Nat}

def ask (u : Bool) : Test := ⟨false,u,false⟩

def close (b : Bool) : Test := ⟨b,false,true⟩

def select (vs : List Bool) (b : Bool) :=
  vs.map ask ++ [close b]

def found : List Bool → List Bool → Bool
  | p::ps,q::qs => (p && q) || found ps qs
  | _,_ => false

variable {ds : List Bool}

theorem selectLaw (l : bs.length = cs.length) :
    let y := row (select cs b) (bs++ds)
    y.pass = found bs cs ∧ y.paid = (b && !found bs cs).toNat := by
  induction bs generalizing cs
  · simp at l
    rw [List.eq_nil_of_length_eq_zero l.symm]
    simp [row,select,close,found]
  rename_i x bs ih
  cases cs
  · simp at l
  rename_i y cs
  obtain ⟨p,w⟩ := ih (cs:=cs) (Nat.succ.inj l)
  change (row (ask y :: select cs b) (x::(bs++ds))).pass = _ ∧
    (row (ask y :: select cs b) (x::(bs++ds))).paid = _
  cases t : (x && y) <;> simp [row,ask,found,t,enter,p,w]

theorem accepted [DecidableEq α] : found (bits (basis g) i) (g.map a) = (decide (i ∈ g) && a i) := by
  induction g
  · simp [basis,bits,found]
  rename_i j g ih
  change found (Listen.spot j i :: bits (basis g) i) (a j :: g.map a) = _
  rw [found,ih]
  by_cases h : i = j
  · subst i
    cases a j <;> simp [Listen.spot]
  · simp [Listen.spot,h]

theorem matching [DecidableEq α] : Universal g (basis g ++ [h]) := by
  intro a
  refine ⟨select (g.map a) false,by simp [select,basis],?_⟩
  intro i m
  have l : (bits (basis g) i).length = (g.map a).length := by simp [bits,basis]
  have e := (selectLaw (b:=false) (ds:=[h i]) l).1
  rw [accepted,decide_eq_true m,Bool.true_and] at e
  simpa [bits] using e

end Pinwheel.Collective.Checkpoint
