import Pinwheel.Collective.FlowDateLine

/-! From a split program through private drains, delayed pins, and a guard that publishes the first missing label. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle Sink
open Inhibit (detector relay)
variable {x : Profile} {y : Cursor}
open Inhibit (Board Group out out_pin reserve endTX)
open SelfClock (raw)
variable {ι : Type} {board : Board a ι} {who : Group ι} {k : ι}
  {w : List (Duplex.Action ι)}
variable {team : List ι} {date lag : ι → Nat} {pin : ι → Nat → Bool}
  {m d q : Nat}

def track (board : Board a ι) (k : ι) (i : Nat) :=
  ((board.d k).run.state i).pins.enabled[1]

def label (who : Group ι) (w : List (Duplex.Action ι)) (k : ι) :=
  w.length - (Duplex.play who Duplex.initial w).detectorHits k

def origin (t n m : Nat) := base t n + 5 + 12*m

structure Exit (board : Board a ι) (team who : Group ι)
    (t : Nat) (w : List (Duplex.Action ι)) (r : Fin 256) : Prop where
  scheduled : Duplex.Given board who t w
  included : team ⊆ who
  contacts : ∀ k ∈ team, Finish (board.d k).run (Duplex.stop t w.length)
    (base t w.length) w.length
  tail : ∀ k ∈ team, Tail (board.d k).image 2 r
  no : ∀ k ∈ team, ∀ j ≥ base t w.length, ((board.d k).run.input j).command ≠ 3

theorem Exit.pulses (x : Exit board team who t w r)
    (path : ∀ k ∈ team, label who w k = m+date k) :
    Pulses team (track board) date (origin t w.length m) 12 (r.val+4) := by
  intro k key i e
  have a := publish x.scheduled (x.included key) (x.contacts k key) (x.tail k key)
  have lo : base t w.length ≤ i := by unfold origin at e; omega
  have u := a.observe (x.tail k key).idle (fun j b => x.no k key j (by omega)) lo
  unfold track origin
  rw [u]
  have z := path k key
  unfold label at z
  omega

theorem bridge (x : Exit board team who t w r)
    (path : ∀ k ∈ team, label who w k = m+date k)
    (shift : ∀ k ∈ team, lag k ≤ d) (u : 2*d < 12)
    (boot : Boot 1 1 h f) (tail : Tail p z r) (arm : f+2 = origin t w.length m+d)
    (shape : r.val+4 = 12+d)
    (wires : Wired h team (track board) lag (origin t w.length m+d)
      (origin t w.length m+12*team.length+2*d)) :
    ∃ a ≤ d, Sends h z (f+1)
      (origin t w.length m+d+5+12*Date.mex (team.map date)+a) (12+d) := by
  have y := x.pulses path
  rw [shape] at y
  exact connect y shift u boot tail arm shape wires

theorem resolved
    (physical : ∀ i, s ≤ i → i ≤ t → ∃ y,
      (h.input i).rawInputs = raw (!(team.any (fun k => pin k (i-lag k)))) y) :
    Wired h team pin lag s t := by
  intro i a b
  obtain ⟨y,o⟩ := physical i a b
  rw [Sense,o,←List.any_eq_true]
  generalize team.any _ = val
  cases y <;> cases val <;> decide +kernel

end Pinwheel.Collective.Flow.Signal
