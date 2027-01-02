import Pinwheel.Collective.AlternateSupply

/-! A TX-only prefix. Parameterize the arrival of the first bit and leave the suffix program free. -/
namespace Pinwheel.Collective.Meter

open Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p} {c : Cell}
variable {w : List Bool}

structure Feed (h : Execution a p) (c : Cell) (f t : Nat) (w : List Bool) : Prop where
  lead : f+3 ≤ t
  start : Alternate.Issue h c f w.length
  stall : ∀ i, f+1 < i → i < t-1 → (h.state i).phase = .boundary →
    (h.state i).canReserve = false
  service : ∃ l : Ledger h, l.Supplied (t-1) (Span.size c) [] w

def last (c : Cell) (t n : Nat) := t-1+Span.size c*n

theorem Feed.park (go : Feed h c f t w) (lo : f+2 ≤ i) (hi : i < t) :
    Span.Ready (h.state i) c w.length 0 ∧
    (h.state i).pins = c.basePins false (decide (w.length = 1)) := by
  obtain ⟨ph,pc,len⟩ := go.start.fetch
  exact Span.prime (h := h) (row := 0) ⟨ph,pc⟩ go.start.word len go.start.pos go.stall lo (by omega)

theorem Feed.sent (go : Feed h c f t w) (tx : c.transmit) (rx : c.receive = false) :
    (∀ j (ok : j < w.length), Comparison.Emits h (t+Span.size c*j)
      (Span.pins c (decide (w.length = j+1)) w[j])) ∧
    Comparison.Fetch (h.state (last c t w.length)) 1 := by
  obtain ⟨l,service⟩ := go.service
  have := go.lead
  have start : Span.Next (h.state (t-1)) c w.length 0 := by
    rw [Span.Next,if_neg (Nat.ne_of_gt go.start.pos)]
    exact (go.park (by omega) (by omega)).1
  have empty := (go.start.clean l go.stall (by omega : f+1 ≤ t-1) (Nat.le_refl _)).1
  obtain ⟨out,_,cut⟩ := Span.transmit l w [] tx rx start empty service
  refine ⟨?_,cut⟩
  intro j ok
  rw [show t+Span.size c*j = t-1+Span.size c*j+1 by omega]
  exact out j ok

theorem Feed.rest (go : Feed h c f t w) (tx : c.transmit) (rx : c.receive = false)
    (endRow : p.fetch 1 = some .halt) (lo : last c t w.length < i)
    (endCmd : ∀ j, last c t w.length < j → j < i → (h.input j).command ≠ 3) :
    (h.state i).pins = p.idle := by
  obtain ⟨pins,phase⟩ := Comparison.halts (go.sent tx rx).2 endRow
  exact (idleAfter (.inl phase) pins endCmd lo).1

end Pinwheel.Collective.Meter
