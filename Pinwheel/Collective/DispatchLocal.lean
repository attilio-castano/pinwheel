import Pinwheel.Collective.DispatchSession
import Pinwheel.Collective.OpportunitySite

/-! Projection to the actual owners. Prices stay at the job desks, scores at the
vehicles, publications at their desks. Selection and timing use only dimensions. -/
namespace Pinwheel.Collective.Dispatch

open Port (car desk cover)
open Opportunity (atSite own first compile Job)

variable {n s t j m : Nat} {o : Gate n} {rs : List (Gate n)}
  {f : Nat → Format n s} {x : Matrix n s} {p : Offer s} {F : Format n s}
  {d : Plan s} {i : Port n}

def checkHere (width : Nat) : Option (List Bool) → Job
  | some cs => .require cs
  | none => .wait (width+1)

def gateHere (t : Nat) (o : Gate n) : Port n → Job
  | car v => checkHere o.word.length (o.test v)
  | desk i => if i = t then .compete (o.word ++ [false]) else .wait (o.word.length+1)
  | cover => .wait (o.word.length+1)

def jobHere (t : Nat) (F : Format n s) (x : Matrix n s) (p : Offer s) (j : Nat) :
    Port n → Job
  | car v => .compete (Listen.encode F.width (F.bid v (x v j)))
  | desk i =>
      if i = t then .compete (Listen.encode F.width (F.fallback p)) else .wait F.width
  | cover => .wait F.width

def ownGates (i : Port n) : Nat → List (Gate n) → List Job
  | _, [] => []
  | t, o::rs => gateHere t o i :: ownGates i (t+1) rs

def ownJobs (i : Port n) (f : Nat → Format n s) (x : Matrix n s) (d : Plan s) :
    Nat → Nat → Nat → List Job
  | _,_,0 => []
  | t,j,m+1 => jobHere t (f j) x (d j) j i :: ownJobs i f x d (t+1) (j+1) m

theorem gate_local : own i (publish t o) = gateHere t o i := by
  rw [own,publisher]
  cases i
  · rename_i v
    simp only [gateHere,publish,office,Gate.role]
    cases o.test v <;> rfl
  · rename_i v
    by_cases y : v = t
    · subst v
      simp only [gateHere,if_true,letters]
      simp [publish,office]
    simp [gateHere,publish,office,y]
  rfl

theorem bid_entry : (contest t F x p j).bits.map (fun b => b i) =
    Listen.encode F.width (number F x p j i) := by
  exact projection (w:=fun i => Listen.encode F.width (number F x p j i)) (binary_length _ _)

theorem job_local : own i (contest t F x p j) = jobHere t F x p j i := by
  rw [own,bid_entry,contest_size]
  cases i
  · rfl
  · rename_i v
    by_cases y : v = t <;> simp [contest,office,jobHere,y,number]
  rfl

theorem gate_list : (invites t rs).map (own i) = ownGates i t rs := by
  induction rs generalizing t
  · rfl
  rename_i o rs ih
  rw [invites,List.map_cons,gate_local,ih,ownGates]

theorem job_list :
    (rows f x d t j m).map (own i) = ownJobs i f x d t j m := by
  induction m generalizing j t
  · rfl
  rename_i m ih
  rw [rows,List.map_cons,job_local,ih,ownJobs]

theorem Session.owner (u : Session n s) (m : i ∈ u.members) :
    u.work.map (atSite i) = first (u.start i) ::
      (ownGates i 0 u.gates ++ ownJobs i u.format u.scores u.plan u.gates.length 0 u.jobs).flatMap
        compile := by
  rw [Session.work,Opportunity.independent u.valid m,Session.schedule,assignments,
    Session.pre,List.map_append,invites_length.1,gate_list,job_list]

theorem Session.controller (u : Session n s) (clock : Nat) :
    u.tests clock = Standings.selectAt clock
      (List.replicate (overheadOf u.gates+1) Duplex.empty ++ controls u.format u.select 0 u.jobs) ∧
    u.shift = overheadOf u.gates+1 + overhead u.format u.select 0 u.jobs := by
  rw [Session.tests,Session.shift,masks,offset,Session.pre,invites_length.2]
  exact ⟨rfl,rfl⟩

end Pinwheel.Collective.Dispatch
