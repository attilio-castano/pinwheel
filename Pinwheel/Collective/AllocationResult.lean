import Pinwheel.Collective.AllocationStage

/-! One composition rule with an exact deadline. The input and output
carry the same form of stream and support independent taps. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Nat} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}
open Alternate (Served Source released high Closed returned)
variable {s : Source bus} {rx : Bool}
open Feedback.PairClock (pack)
variable {node : Node bus} {input : Feed}

def Alarm (h : Execution bus p) (t j : Nat) :=
  ∃ d, d < 2 ∧ Alternate.Edge h t (t+12*j+4+d)

def position (t i : Nat) := (i-(t+4))/12

structure Result (node : Node bus) (bid : Bid) (z : Stream) (t n m g : Nat) : Prop where
  reply : node.readout n = clip n (bid.win z)
  carry : Alarm node.carry.run t (endRow z n g)
  claim : ∃ u, u < m ∧ Alarm node.claim.run t u ∧ Report bid z n g u
  forward : Alarm node.forward.run (t+6) (endRow z n g + bid.cap)
  path : Holds node.out (t+12) m (bid.out z)

theorem Alarm.read (a : Alarm h t j) (edge : Alternate.Edge h t i) :
    position t i = j ∧ (i-(t+4))%12 < 2 := by
  obtain ⟨d,lt,seen⟩ := a
  rw [edge.unique seen,position]
  omega

theorem Stage.result (s : Stage node input bid t n m) (data : Holds input t m z)
    (tail : Tail n g z) (room : endRow z n g + bid.cap < m) :
    Result node bid z t n m g := by
  have wants := s.sends.tail
  have A : Running copy node.carry.run t m n z := s.carry.run rfl (data false)
  have V : Running veto node.claim.run t m bid.cap (bid.ask z) :=
    s.claim.run rfl ((data true).and (s.sends.line _))
  have a : Found z m (n+1) (endRow z n g) := ⟨by omega,tail.terminal⟩
  obtain ⟨u,le,yes⟩ := tail.credit wants
  have v : Found (bid.ask z) m (bid.cap+1) u := ⟨by omega,yes⟩
  have eligible := A.copying tail a
  have claimed := V.vetoing v
  have wire : Carries node.control (t+6) m (bid.out z) :=
    (eligible.next _ _).and (claimed.next _ _)
  have B := s.forward.run rfl wire
  have next := tail.pass wants
  have b : Found (bid.out z) m (n+1) (endRow z n g + bid.cap) := by
    rw [← conservation]
    exact ⟨by rwa [conservation],next.terminal⟩
  have port := B.copying next b
  have size : n ≤ m := by unfold endRow at room; omega
  exact ⟨s.receives.award s.sends size claimed,A.time a,
    ⟨u,v.1,V.time v,tail.report wants yes⟩,B.time b,fun k => port.next 0 (node.next k)⟩

end Pinwheel.Collective.Allocation
