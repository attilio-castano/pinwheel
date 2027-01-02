import Pinwheel.Collective.DispatchInvite

/-! The controller publishes offers from distinct desks. Vehicle eligibility is
the intersection of the tests it chose locally. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

open Opportunity (pool receipt Valid at_exit complete)

variable {f : Nat → Format n s} {xs : List (Round (Port n))} {rs us vs : List (Gate n)} {o : Gate n}

def admit (b : Pool n) (rs : List (Gate n)) : Pool n :=
  fun v => b v && rs.all (fun o => o.admit v)

def invites : Nat → List (Gate n) → List (Round (Port n))
  | _,[] => []
  | t,o::rs => publish t o :: invites (t+1) rs

def overheadOf (rs : List (Gate n)) := (rs.map (fun o => o.word.length + 2)).sum

theorem invites_length : (invites t rs).length = rs.length ∧
    Opportunity.length (invites t rs) = overheadOf rs := by
  induction rs generalizing t
  · simp [invites,Opportunity.length,overheadOf]
  rename_i o rs ih
  rw [invites,List.length_cons,List.length_cons,ih.1,Opportunity.length,publisher,ih.2]
  simp [overheadOf]

theorem invites_valid (y : cover ∈ g) : Valid g shield (invites t rs) := by
  induction rs generalizing t
  · simp [Valid,invites]
  rename_i o rs ih
  intro v q
  rw [invites,List.mem_cons] at q
  rcases q with rfl|u
  · exact permitted y
  exact ih _ u

theorem invites_append :
    invites t (us++vs) = invites t us ++ invites (t+us.length) vs := by
  induction us generalizing t
  · simp [invites]
  rename_i o us ih
  rw [List.cons_append,invites,invites,ih,List.cons_append,List.length_cons]
  rw [show t+1+us.length = t+(us.length+1) by omega]

theorem entry (q : Ready g l t (rs.length+m)) :
    Ready g (pool g l (invites t rs)) (t+rs.length) m ∧
    free (pool g l (invites t rs)) = admit (free l) rs := by
  induction rs generalizing l t
  · refine ⟨by simpa [invites,pool] using q,?_⟩
    funext i
    simp [invites,pool,admit]
  rename_i o rs ih
  rw [List.length_cons,Nat.succ_add] at q
  have y := q.advance (row:=publish t o) (roles:=o.role) rfl
  obtain ⟨w,a⟩ := ih y
  rw [invites,Opportunity.pool_cons,List.length_cons,show t+(rs.length+1) = t+1+rs.length by omega]
  refine ⟨w,?_⟩
  rw [a,qualify q]
  funext i
  simp [admit,Bool.and_assoc]

theorem prerequisite (w : Ready g l t ((us++o::vs).length+m)) :
    receipt g l (invites t (us++o::vs) ++ xs) (car v) = us.length+1 ↔
      admit (free l) us v = true ∧ o.admit v = false := by
  have y : Ready g l t (us.length+(vs.length+m+1)) := by
    rw [List.length_append,List.length_cons] at w
    rw [show us.length+(vs.length+m+1) = us.length+(vs.length+1)+m by omega]
    exact w
  obtain ⟨q,z⟩ := entry y
  rw [invites_append,invites,List.append_assoc,List.cons_append]
  rw [← (invites_length (t:=t) (rs:=us)).1,exit_at]
  rw [invites_length.1,permit q,←z]
  rfl

theorem starts_jobs :
    let xs := invites 0 rs
    let g := ports n (rs.length+m)
    let l := initial b
    Ready g (pool g l xs) xs.length m ∧ free (pool g l xs) = admit b rs := by
  dsimp only
  rw [invites_length.1]
  have h := entry (rs:=rs) (m:=m) (setup (b:=b)).2
  rw [Nat.zero_add] at h
  exact h

end Pinwheel.Collective.Dispatch
