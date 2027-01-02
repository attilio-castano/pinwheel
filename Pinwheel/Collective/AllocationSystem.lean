import Pinwheel.Collective.AllocationSupply

/-! Connect any bank of vetoing suppliers. Every requester reads its own
answer, including late requesters with independent path delays. -/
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
variable {xs : List (Entry bus)} {e : Entry bus}

def pool {U : Type} (permit : U → Stream) : Stream := fun j => ∀ u, permit u j

def supplies {U : Type} (offers : U → Source bus) (lag : Bool → U → Lag) : Feed :=
  fun b i => ∀ u, offer (offers u) (lag b u) i

variable {U : Type} {permit : U → Stream} {offers : U → Source bus}
variable {delay : Bool → U → Lag}

theorem supplied (go : ∀ u, Sends (offers u) false t n (permit u)) :
    Holds (supplies offers delay) t m (pool permit) ∧ Tail n 0 (pool permit) := by
  constructor
  · intro b j lt
    refine ⟨fun ok u => ((go u).line (m := m) (delay b u) j lt).core (ok u),?_⟩
    intro no i lo hi on
    exact no (fun u => ((go u).high _ lo hi).mp (on u))
  intro j le
  exact iff_of_true (fun u => ((go u).tail j le).mpr le) le

theorem system (go : ∀ u, Sends (offers u) false t n (permit u))
    (chain : Connected n xs (supplies offers delay) t m) (room : budget xs n ≤ m) :
    Checked n xs (pool permit) t m 0 ∧
    ∀ rows, Ledger n (pool permit) (bids xs) rows ↔ rows = received xs n := by
  obtain ⟨data,tail⟩ := supplied (delay := delay) (m := m) go
  have checked := chain.enough data tail room
  exact ⟨checked,checked.stable⟩

theorem count (go : ∀ u, Sends (offers u) false t n (permit u))
    (chain : Connected n (xs++[e]) (supplies offers delay) t m)
    (room : budget (xs++[e]) n ≤ m) :
    (∃ i, Alternate.Edge e.1.forward.run (t+12*xs.length+6) i) ∧
      ∀ i, Alternate.Edge e.1.forward.run (t+12*xs.length+6) i →
        amount n (cost (xs++[e])) (t+12*xs.length+6) i = hits (pool permit) n := by
  have checked := (system go chain room).1
  obtain ⟨_,_,seen⟩ := checked.last
  exact ⟨⟨_,seen⟩,fun _ edge => checked.supply edge⟩

end Pinwheel.Collective.Allocation
