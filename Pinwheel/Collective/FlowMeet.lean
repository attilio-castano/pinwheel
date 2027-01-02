import Pinwheel.Collective.FlowLibrary

/-! Select a bank and assign jobs. Their objections address the next
program, using the same controller for invitations and the response. -/
namespace Pinwheel.Collective.Flow.Library

open Duplex hiding state
open Screen (Mask everybody nobody enroll seen)
open Silence (state group keep pick Date addSite)

variable {ι : Type} {g : List ι} {x y m f : Mask ι}
  {H : Mask ι → Mask ι} {t a b n j : Nat}
  {P : Choice.Rule ι} {l : List (Date ι)} {q : Listen.Test}
  {v : Mask ι → Bool}

def requests (g : List ι) (x : Mask ι) (ds : List (Field ι)) :=
  (load g x).thenDo (screen g ds)

def elect (r : Choice.Plan P a b t) (x : Mask ι) (ds : List (Field ι)) :=
  (requests P.jobs x ds).thenDo (equip (policy r))

def meeting (r : Choice.Plan P a b t) (x : Mask ι) (ds : List (Field ι))
    (f : Mask ι) (l : List (Date ι)) :=
  (elect r x ds).thenDo (scan P.jobs f l)

def success (P : Choice.Rule ι) (x : Mask ι) (ds : List (Field ι)) (l : List (Date ι)) :=
  Silence.feasible P.jobs (P.select (invited ds x)) l

def firstDate (ds : List (Field ι)) (t : Nat) := 1+ds.length+t

def lastVote (ds : List (Field ι)) (t : Nat) (l : List (Date ι)) :=
  firstDate ds t + (l.length+1)

variable {r : Choice.Plan P a b t} {ds : List (Field ι)}

theorem tally :
    (meeting r x ds f l).Sees (lastVote ds t l)
      (fun _ => !(success P x ds l)) .early := by
  exact succeeds.right (elect r x ds)

theorem automatic (c : Covers g) (u : WithHelper g H t) :
    ((calendar c f l).thenDo u).Sees (l.length+1)
      (fun z => !Silence.feasible g z l) .early := by
  exact (result c).left u

theorem next (s : WithHelper P.jobs H n) :
    ((meeting r x ds f l).thenDo ((recover P.full).thenDo s)).Sees
       (lastVote ds t l) (fun _ => !success P x ds l) .early := by
  exact tally.left _

theorem budget :
    (meeting r x ds f l).code.length = lastVote ds t l+1 := by
  exact (meeting r x ds f l).time

open Program.StreamingReady Pipeline

variable {p o start : Nat} {board : Inhibit.Board p (Option ι)} {b₁ b₂ : Program}
  {meter : Execution p b₁} {rx : Execution o b₂}

theorem device
    (d : Listen.Read board meter rx (group P.jobs) start (meeting r x ds f l).code
      (lastVote ds t l) true .early) :
    Cadence.Sample rx (start+1)
      (stamp start (lastVote ds t l+1) (lastVote ds t l+(!success P x ds l).toNat))
      (success P x ds l = true) := by
  have h := (tally (r:=r) (x:=x) (ds:=ds) (f:=f) (l:=l) ()).low d
  rw [budget] at h
  rwa [show lastVote ds t l+1+(!success P x ds l).toNat-1 =
    lastVote ds t l+(!success P x ds l).toNat by omega] at h

end Pinwheel.Collective.Flow.Library
