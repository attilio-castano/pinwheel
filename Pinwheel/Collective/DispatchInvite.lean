import Pinwheel.Collective.DispatchCount

/-! Publish a set privately chosen at one desk. A vehicle can require membership
or ignore this test. The low stop bit keeps the publisher's word legal. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {z : Port n}

structure Gate (n : Nat) where
  word : List Bool
  test : Fin n → Option (List Bool)
  size : ∀ v cs, test v = some cs → word.length = cs.length

def Gate.role (r : Gate n) (v : Fin n) :=
  match r.test v with
  | some cs => Role.check cs
  | none => Role.idle

def Gate.admit (r : Gate n) (v : Fin n) :=
  match r.test v with
  | some cs => Opportunity.accepts cs r.word
  | none => true

def signal (t : Nat) (r : Gate n) : Port n → List Bool := fun i =>
  if i = desk t then r.word ++ [false] else []

def publish (t : Nat) (r : Gate n) : Round (Port n) :=
  ⟨columns (r.word.length+1) (signal t r),office t r.role⟩

variable {r : Gate n}

theorem publisher : (publish t r).bits.length = r.word.length + 1 := by
  simp [publish,columns]

theorem letters :
    (publish t r).bits.map (fun f => f (desk t)) = r.word ++ [false] := by
  have y : (signal t r (desk t)).length = r.word.length+1 := by simp [signal]
  exact (projection y).trans (if_pos rfl)

theorem single_bid : bids (publish t r) z = true ↔ z = desk t := by
  cases z
  · rename_i v
    simp [bids,publish,office,Gate.role]
    split <;> simp
  · rename_i v
    by_cases h : v = t <;> simp [bids,publish,office,h]
  simp [bids,publish,office]

theorem public_word (m : Ready g l t (k+1)) :
    observed g l (publish t r) = r.word ++ [false] := by
  have e := m.first (row:=publish t r) (roles:=r.role) rfl
  have q : label (publish t r).bits (desk t) = winner g l (publish t r) := by
    apply (first_iff e).mpr
    intro i c
    rw [single_bid.mp c.2.1]
    exact Nat.le_refl _
  rw [actual_bits q,letters]

theorem permitted (m : cover ∈ g) : Legal g shield (publish t r) := by
  refine ⟨⟨cover,m,rfl⟩,?_,?_,?_⟩
  · intro i _ e
    cases i <;> simp_all [shield,publish,office]
  · intro i _ y
    rw [single_bid.mp y]
    have p : (((publish t r).bits.map fun b => b (desk t)).any fun a => !a) = true := by
      rw [letters]
      simp
    simpa only [hasZero,List.any_map,Function.comp_def] using p
  intro i _ cs e
  rw [publisher]
  cases i <;> simp [publish,office,Gate.role] at e
  · split at e
    · rename_i v w z
      rw [←Role.check.inj e,r.size _ w z]
    · contradiction
  split at e <;> contradiction

theorem ignore_stop {bs cs : List Bool} (e : bs.length = cs.length) :
    Opportunity.accepts cs (bs ++ [false]) = Opportunity.accepts cs bs := by
  induction cs generalizing bs
  · rfl
  rename_i x cs ih
  cases bs
  · simp at e
  rename_i y bs
  have p := ih (bs:=bs) (by simpa using e)
  simp only [Opportunity.accepts,List.cons_append,List.zipWith_cons_cons,List.any_cons] at p ⊢
  rw [p]

theorem permit (m : Ready g l t (k+1)) :
    remains g l (publish t r) (car v) = r.admit v := by
  rw [remains,if_neg (by simp [single_bid]),public_word m]
  simp only [publish,office,Gate.role,Gate.admit]
  cases e : r.test v
  · rfl
  exact ignore_stop (r.size _ _ e)

theorem qualify (m : Ready g l t (k+1)) :
    free (after g l (publish t r)) = fun v => free l v && r.admit v := by
  funext v
  rw [free,after,permit m]
  rfl

end Pinwheel.Collective.Dispatch
