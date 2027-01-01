import Pinwheel.Collective.DispatchAdmission

/-! A complete program with an independent input at each owner. The public
policy can ask any question of the selected staffing count. -/
namespace Pinwheel.Collective.Dispatch

open Port (cover car desk)
open Opportunity (pool receipt Valid)

variable {n s : Nat}

structure Session (n s : Nat) where
  enabled : Pool n
  gates : List (Gate n)
  jobs : Nat
  scores : Matrix n s
  plan : Plan s
  format : Nat → Format n s
  select : Word
  ok : Supports format select

namespace Session

variable (u : Session n s)

def members := ports n (u.gates.length + u.jobs)

def start := initial u.enabled

def pre := invites 0 u.gates

def schedule := assignments u.pre u.format u.scores u.plan u.jobs

def work := Opportunity.tape shield u.start u.schedule

def active := admit u.enabled u.gates

def service := staffed u.scores u.active u.plan

def answer := count (chooseBits u.select u.service) 0 u.jobs

def bill := receipt u.members u.start u.schedule

def contacts := Opportunity.length u.schedule + 1

def shift := offset u.pre u.format u.select u.jobs

def tests := masks u.pre u.format u.select u.jobs

def lookup (policy : Skew.Line) : Skew.Line :=
  fun k => u.shift ≤ k ∧ policy (k-u.shift)

theorem formed : Opportunity.Start u.members shield u.start ∧
    Ready u.members (pool u.members u.start u.pre) u.pre.length u.jobs ∧
    free (pool u.members u.start u.pre) = u.active := by
  exact ⟨setup.1,starts_jobs⟩

theorem valid : Valid u.members shield u.schedule := by
  intro row e
  have y := u.formed.2.1.cover_mem
  rcases List.mem_append.mp e with m|m
  · exact invites_valid y _ m
  exact rows_valid y u.ok.all _ m

theorem size : u.contacts = overheadOf u.gates + slots u.format 0 u.jobs + 1 := by
  rw [contacts,schedule,assignments,
    (Opportunity.compose (h:=shield) (i:=cover) (g:=u.members) (a:=u.start)).2.1,
    rows_length.2,pre,invites_length.2]

theorem meter (clock : Nat) :
    Opportunity.address u.members u.start u.schedule (u.tests clock) clock = u.shift+u.answer ∧
    u.shift + count u.select 0 u.jobs = u.contacts := by
  exact ⟨bill_address u.formed.2.1 u.ok u.formed.2.2,slot_price⟩

theorem awards : Issued u.scores u.active u.plan u.gates.length u.jobs u.bill := by
  have z := issued (d:=u.plan) (x:=u.scores) u.formed.2.1 u.ok.all u.formed.2.2
  have p : u.pre.length = u.gates.length := invites_length.1
  rw [p] at z
  exact z

theorem disabled (v : Fin n) : u.bill (car v) = 0 ↔ u.enabled v = false := by
  exact (Opportunity.meanings (k:=0)).1

theorem declined {us vs : List (Gate n)} {o : Gate n} (v : Fin n)
    (h : u.gates = us ++ o::vs) :
    u.bill (car v) = us.length+1 ↔ admit u.enabled us v = true ∧ o.admit v = false := by
  have a : Ready u.members u.start 0 ((us ++ o::vs).length+u.jobs) := by
    rw [←h]
    exact setup.2
  rw [bill,schedule,assignments,pre,h]
  exact prerequisite a

theorem lookup_at (policy : Skew.Line) : u.lookup policy (u.shift+u.answer) = policy u.answer := by
  simp [lookup]

theorem read_job {j : Nat} (e : u.select = fun i => i == j) (p : j < u.jobs) :
    u.answer = (u.service j).toNat := by
  simp [answer,e,one_job,p]

open Program.StreamingReady Pipeline

variable {depth height clock : Nat} {board : Inhibit.Board depth (Port n)}
  {prog readout : Program} {counter : Execution depth prog}
  {rx : Execution height readout} {policy : Skew.Line}

theorem physical
    (ready : Duplex.Given board u.members clock u.work)
    (clear : Duplex.Clear board u.members (Duplex.stop clock u.contacts) u.contacts)
    (still : Duplex.Still board u.members (Duplex.stop clock u.contacts) u.contacts)
    (conf : Duplex.CounterAt board u.members counter (u.tests clock) clock u.work)
    (query : Duplex.Policy counter rx clock u.contacts (u.lookup policy)) :
    Duplex.observed board u.members clock (u.contacts+1) =
      Opportunity.transcript u.members u.start u.schedule ++ [Duplex.empty] ∧
    Cadence.Sample rx (clock+1) (Duplex.stamp clock u.contacts (u.shift+u.answer))
      (policy u.answer) ∧
    Issued u.scores u.active u.plan u.gates.length u.jobs u.bill ∧
    ∀ i ∈ u.members, shield i = false →
      Opportunity.ResultAt board clock u.contacts i (u.bill i) := by
  obtain ⟨obs,sample,dates⟩ := Opportunity.physical u.formed.1 u.valid ready clear still conf query
  rw [(u.meter clock).1,u.lookup_at] at sample
  exact ⟨obs,sample,u.awards,dates⟩

end Session

end Pinwheel.Collective.Dispatch
