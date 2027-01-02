import Pinwheel.Collective.MirrorRow

/-! The reverse link passes a single number and exposes each
intermediate answer on the corresponding BUSY output. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src back : Taps}
variable {row : Row bus}

structure Back (a : Row bus) (later : Taps) (t n m k : Nat) : Prop where
  clock : ∃ lag bar,
    Attached timer a.reflect.run (together (quietPin a.port.run 0 lag) bar) t m k ∧
    Level bar t (force n k)
  mask : ∃ lag bar, Attached veto a.veto.run (together (quietPin a.reflect.run 0 lag) bar)
    (origin t k) (2*n+2) n ∧ Level bar (origin t k) (limit n (n-a.job.start))
  result : ∃ l r, Attached copy a.reply.run (together (later l) (quietPin a.veto.run 0 r))
    (origin t k+6) (n+1) 0

def Date (back : Taps) (t s : Nat) := ∀ lag, levelAfter (back lag) t s

structure Receipt (a : Row bus) (t n k j s : Nat) : Prop where
  rank : Alarm a.port.run t j
  timer : Alarm a.reflect.run t (k+(n-j))
  block : Alarm a.veto.run (origin t k) (2*n+1-((n-a.job.start)-(n-j)))
  reply : Alarm a.reply.run (origin t k+6) s
  le : s ≤ n
  output : Date a.high (origin t k+6+12) s

theorem Back.answer (link : Back row back t n m k)
    (sent : Sent row full z t n m d) (arrival : Date back (origin t k+6) s)
    (slot : s ≤ n) (pad : n ≤ k) (fit : k+n < m) :
    ∃ j, Ordinal.At ((row.bids n).ask z) (Hall.rank row.bit row.job.units) j ∧
      Receipt row t n k j (Hall.hold (n-j) (n-row.job.start) s) := by
  obtain ⟨j,rank,bell,seen⟩ := sent.select
  have yes := rank.2.1.2
  simp only [Row.bids,Hall.Job.bid] at yes
  have lo : n-j ≤ n-row.job.start := by omega
  have hi : n-row.job.start ≤ n := by omega
  obtain ⟨a,y,timer,clock⟩ := link.clock
  obtain ⟨rev,date⟩ := reflect timer (seen 0 a) clock pad fit
  obtain ⟨b,w,mask,limit⟩ := link.mask
  obtain ⟨drain,block⟩ := vetoWindow mask (date 0 b) limit hi lo
  obtain ⟨l,r,take⟩ := link.result
  obtain ⟨alarm,next⟩ := waitFree take (block 0 r) (arrival l) hi lo slot
  exact ⟨j,rank.2,bell,rev,drain,alarm,by unfold Hall.hold; split <;> omega,next 0⟩

end Pinwheel.Collective.Mirror
