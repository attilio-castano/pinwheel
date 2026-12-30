import Pinwheel.Collective.BookingPorts

/-! A simultaneous network theorem from the participants' accepted
TX bits and RX capacity through a two-word guard and back into every
RX record. The preamble, drain, and host service are assumptions. -/
namespace Pinwheel.Collective.Booking

open Program.StreamingReady Cycle Pipeline

/-- All sources reserve their first bit at t. The guard accepts
START at f. L is the number of symbols before the first date. -/
structure Network (m D r a t f L x cap : Nat) (lo hi : Fin 256) (c : Profile)
    (h : Execution b p) (ds : List (Fin n → Day)) (senders : Fin n → Execution e q)
    (book : ∀ k, Ledger (senders k)) (bits : Fin n → List Bool) (lag : Fin n → Nat → Nat) : Prop where
  layout : Layout m D c
  mask : c.mask = 1
  value : c.value = 1
  setup : Setup m D c h f a x cap (ds.map joint)
  rate : r = 1 ∨ r = 2
  size : r*Span.size (port lo hi) = 2*c.gap
  low : lo.val+r = 3
  offset : r*(t+Span.size (port lo hi)*L) = a
  ready : ∀ k, Span.Next ((senders k).state t) (port lo hi) (bits k).length 0
  fresh : ∀ k, ((book k).record t).consumed = []
  given : ∀ k, (book k).Supplied t (Span.size (port lo hi)) [] (bits k)
  space : ∀ k, Span.Space (senders k) (port lo hi) t (Span.size (port lo hi)) (bits k).length
  encoded : ∀ k j, ∀ hj : j < ds.length, ∀ i, i < m →
    (bits k)[position m L j i]? = some (ds[j] k i)
  collect : ∀ k j, j < ds.length → ∀ i, i < m → position m L (j+1) i < (bits k).length
  delay : Taps D lag
  margin : r+D ≤ c.gap
  room : D < r
  forward : ∀ z, (h.input z).rawInputs[0] = wires (fun k => drive (senders k) r) lag z
  back : ∀ k z, ∃ g, D+g < c.gap ∧
    ((senders k).input z).rawInputs[0] = !(h.state (r*z+(r-1)-g)).pins.enabled[0]

variable {b e n m D r a t f L x cap : Nat} {p q : Program} {lo hi : Fin 256} {c : Profile}
variable {h : Execution b p} {ds : List (Fin n → Day)} {senders : Fin n → Execution e q}
variable {book : ∀ k, Ledger (senders k)} {bits : Fin n → List Bool} {lag : Fin n → Nat → Nat}
variable (net : Network m D r a t f L x cap lo hi c h ds senders book bits lag)

include net

theorem Network.duplex (k : Fin n) : Span.Transfer (book k) (port lo hi) t (bits k) 0 [] := by
  exact Span.duplex (book k) _ _ rfl (net.ready k) (net.fresh k) (net.given k) (net.space k)

theorem Network.play : Play m D c h f a x cap (ds.map joint) := by
  refine ⟨net.setup, wired net.layout net.mask net.value ?_ net.delay net.margin net.room net.forward⟩
  intro j hj k
  exact sends net.layout net.rate (net.duplex k) net.size net.offset (net.encoded k j hj)

theorem Network.solve : Answer m D c h a x cap (ds.map joint) ∧
    ∀ (k : Fin n) (j : Nat), ∀ hj : j < ds.length, ∀ i, i < m →
      let z := t+Span.size (port lo hi)*position m L (j+1) i
      let stage := best m ((ds.map joint).take j) x % width m
      ((book k).record (z+Span.size (port lo hi))).captured =
        ((book k).record z).captured ++ [decide (stage = 2*i ∧ joint ds[j] i)] := by
  have answer := schedule net.layout net.play
  refine ⟨answer, ?_⟩
  intro k j hj i hi
  have qj : j < (ds.map joint).length := by simpa using hj
  have got := choice net.layout hi net.rate (net.duplex k) net.size net.low net.offset
    (net.collect k j hj i hi) (answer.actions.lookup qj) (net.back k)
  simpa only [List.getElem_map] using got

end Pinwheel.Collective.Booking
