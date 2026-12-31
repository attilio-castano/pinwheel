import Pinwheel.Collective.AllocationRead

/-! A stage reads the incoming line twice, with potentially different
delays, and a local TX bit. No downstream path feeds an upstream stage. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}
open Alternate (Served Source released high Closed returned)
variable {s : Source bus} {rx : Bool}
open Feedback.PairClock (pack)

abbrev Feed := Bool → Line

def Holds (x : Feed) (t m : Nat) (z : Stream) :=
  ∀ b, Carries (x b) t m z

structure Node (bus : Nat) where
  carry : Chip bus
  claim : Chip bus
  forward : Chip bus
  source : Source bus
  count : Nat
  data : Lag
  up : Lag
  vetoLag : Lag
  next : Bool → Lag

def Node.readout (a : Node bus) (n : Nat) := receipt a.source n a.count

def Node.out (a : Node bus) : Feed :=
  fun b => quietPin a.forward.run 0 (a.next b)

def Node.control (a : Node bus) :=
  together (quietPin a.carry.run 0 a.up) (quietPin a.claim.run 0 a.vetoLag)

structure Setup (g : Shape) (h : Execution bus p) (t c : Nat) : Prop where
  launch : ∃ f, Launch g h f c ∧ f+12 = t
  last : Alignment.Final h t

structure Stage (a : Node bus) (input : Feed) (bid : Bid) (t n m : Nat) : Prop where
  sends : Sends a.source true t n bid.wants
  receives : Receives a.source a.claim t n a.count
  A : Setup copy a.carry.run t n
  V : Setup veto a.claim.run t bid.cap
  B : Setup copy a.forward.run (t+6) n
  left : ∃ clock, Beat clock t m ∧ ∀ i, t ≤ i+7 →
    (a.carry.run.input i).rawInputs = pack (decide (clock i ∧ input false i)) true
  right : ∃ clock, Beat clock t m ∧ ∀ i, t ≤ i+7 →
    (a.claim.run.input i).rawInputs =
      pack (decide (clock i ∧ input true i)) (decide (offer a.source a.data i))
  back : ∃ clock, Beat clock (t+6) m ∧ ∀ i, t+6 ≤ i+7 →
    (a.forward.run.input i).rawInputs = pack (decide (a.control i)) (decide (clock i))

variable {node : Node bus} {input : Feed}

theorem Stage.carry (s : Stage node input bid t n m) :
    Clocked copy node.carry.run (input false) t m n := by
  obtain ⟨clock,time,pins⟩ := s.left
  refine ⟨s.A.launch,s.A.last,clock,time,?_⟩
  intro i lo
  rw [show copy.sense = true from rfl,packed (pins i lo)]
  simp

theorem Stage.claim (s : Stage node input bid t n m) :
    Clocked veto node.claim.run (together (input true) (offer node.source node.data)) t m bid.cap := by
  obtain ⟨clock,time,pins⟩ := s.right
  refine ⟨s.V.launch,s.V.last,clock,time,?_⟩
  intro i lo
  rw [show veto.sense = true from rfl,packed (pins i lo)]
  simp [together,and_assoc]

theorem Stage.forward (s : Stage node input bid t n m) :
    Clocked copy node.forward.run node.control (t+6) m n := by
  obtain ⟨clock,time,pins⟩ := s.back
  refine ⟨s.B.launch,s.B.last,clock,time,?_⟩
  intro i lo
  rw [show copy.sense = true from rfl,packed (pins i lo)]
  simp [and_comm]

end Pinwheel.Collective.Allocation
