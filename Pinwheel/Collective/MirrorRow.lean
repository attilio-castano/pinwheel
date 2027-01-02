import Pinwheel.Collective.MirrorRanks

/-! Forward handoff in one period. The rank counters
are independent of the allocation and share its clock. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src back : Taps}

structure Row (bus : Nat) where
  job : Hall.Job
  bit : Bool
  carry : Chip bus
  claim : Chip bus
  pass : Chip bus
  ranks : Nat → Chip bus
  reflect : Chip bus
  veto : Chip bus
  reply : Chip bus

def Row.bids (a : Row bus) (n : Nat) := a.job.bid n
def Row.out (a : Row bus) : Taps := quietPin a.pass.run 0
def Row.high (a : Row bus) : Taps := quietPin a.reply.run 0
def Row.port (a : Row bus) := a.ranks (index a.bit a.job.units)
def Row.readout (a : Row bus) (t n : Nat) := meter a.ranks t n a.job.units

structure Front (a : Row bus) (full : Bool) (src : Taps) (t n m : Nat) : Prop where
  pos : 0 < a.job.units
  send : Listen copy a.carry.run src clear t m n
  cut : Filter veto a.claim.run src (a.bids n) t m a.job.units
  write : ∃ l r, Attached copy a.pass.run
    (together (quietPin a.carry.run 0 l) (quietPin a.claim.run 0 r)) (t+6) m n
  watch : Bank a.ranks src (a.bids n) t m a.bit full

structure Sent (a : Row bus) (full : Bool) (z : Allocation.Stream) (t n m d : Nat) : Prop where
  awards : full → a.readout t n = clip n ((a.bids n).win z)
  carry : Alarm a.carry.run t (endRow z n d)
  claim : ∃ u, u < m ∧ Alarm a.claim.run t u ∧ Report (a.bids n) z n d u
  pass : Alarm a.pass.run (t+6) (endRow z n d + a.job.units)
  flow : Transport a.out (t+12) (m-1) ((a.bids n).out z)
  select : ∃ u, Found ((a.bids n).ask z) m (Hall.rank a.bit a.job.units) u ∧
    Alarm a.port.run t u ∧ ∀ v lag, Level (quietPin a.port.run v lag) t (fun j => u < j)

variable {row : Row bus}

theorem Front.sendOn (link : Front row full src t n m)
    (data : Transport src t m z) (tail : Tail n d z)
    (room : endRow z n d + (row.bids n).cap < m) : Sent row full z t n m d := by
  have want : Tail n 0 (row.bids n).wants := row.job.tail n
  have A := link.send.pass data
  have V := (link.cut.wire rfl data).run
  have a : Found z m (n+1) (endRow z n d) := ⟨by omega,tail.terminal⟩
  obtain ⟨u,le,on⟩ := tail.credit want
  have v : Found ((row.bids n).ask z) m ((row.bids n).cap+1) u := ⟨by omega,on⟩
  obtain ⟨l,r,back⟩ := link.write
  have input := ((A.copying tail a).next 0 l).and ((V.vetoing v).next 0 r)
  have B : Running copy row.pass.run (t+6) m n ((row.bids n).out z) :=
    (back.positive rfl).run input
  have next := tail.pass want
  have stop : Found ((row.bids n).out z) m (n+1) (endRow z n d + (row.bids n).cap) := by
    rw [← conservation]
    exact ⟨by rwa [conservation],next.terminal⟩
  refine ⟨?_,A.time a,⟨u,v.1,V.time v,tail.report want on⟩,B.time stop,?_,
    link.watch.select data tail want room link.pos⟩
  · intro eq
    subst full
    exact link.watch.read data tail want room
  intro lag j lt
  exact (B.copying next stop).next 0 lag j (by omega)

end Pinwheel.Collective.Mirror
