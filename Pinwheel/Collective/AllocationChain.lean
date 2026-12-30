import Pinwheel.Collective.AllocationResult

/-! Place one physical stage per requester. One period is spent
advancing between stages. No reset is needed within the chain. -/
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
abbrev Entry (bus : Nat) := Node bus × Bid
variable {xs : List (Entry bus)} {e : Entry bus}

def cost (xs : List (Entry bus)) := (xs.map fun e => e.2.cap).sum

def bids (xs : List (Entry bus)) := xs.map Prod.snd

def received (xs : List (Entry bus)) (n : Nat) :=
  xs.map fun e => e.1.readout n

def Connected (n : Nat) : List (Entry bus) → Feed → Nat → Nat → Prop
  | [], _, _, _ => True
  | e::xs, input, t, m =>
    Stage e.1 input e.2 t n m ∧ Connected n xs e.1.out (t+12) (m-1)

def Checked (n : Nat) : List (Entry bus) → Stream → Nat → Nat → Nat → Prop
  | [], _, _, _, _ => True
  | e::xs, x, t, m, g =>
    Result e.1 e.2 x t n m g ∧
      Checked n xs (e.2.out x) (t+12) (m-1) (g+short e.2 x n)

theorem cost.cons (e : Entry bus) (xs : List (Entry bus)) :
    cost (e::xs) = e.2.cap + cost xs := by
  simp [cost]

theorem Connected.check (c : Connected n xs input t m) (supply : Holds input t m z)
    (tail : Tail n g z) (room : endRow z n g + cost xs + xs.length ≤ m) :
    Checked n xs z t m g := by
  induction xs generalizing input t m g z
  · trivial
  rename_i e xs ih
  rw [cost.cons,List.length_cons] at room
  obtain ⟨stage,rest⟩ := c
  have result := stage.result supply tail (by omega)
  refine ⟨result,ih rest ?_ (tail.pass stage.sends.tail) ?_⟩
  · exact fun b j lt => result.path b j (by omega)
  rw [conservation]
  omega

theorem Checked.allocation (checked : Checked n xs z t m g) :
    received xs n = awards n z (bids xs) := by
  induction xs generalizing t m g z
  · rfl
  rename_i e xs ih
  obtain ⟨result,rest⟩ := checked
  change e.1.readout n :: received xs n = clip n (e.2.win z) :: awards n (e.2.out z) (bids xs)
  rw [result.reply,ih rest]

theorem Checked.stable (checked : Checked n xs z t m g) (rows : List Stream) :
    Ledger n z (bids xs) rows ↔ rows = received xs n := by
  rw [checked.allocation,unique]

end Pinwheel.Collective.Allocation
