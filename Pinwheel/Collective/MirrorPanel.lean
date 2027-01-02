import Pinwheel.Collective.MirrorFinish

/-! Spatial composition. One grid period per stage on each path,
with a common tail for outstanding transactions. No adaptive launch. -/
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
variable {xs : List (Row bus)} {lossChip : Chip bus} {ts : List Nat}

def jobs (xs : List (Row bus)) := xs.map Row.job
def prefs (xs : List (Row bus)) := xs.map Row.bit
def book (n : Nat) (xs : List (Row bus)) := Hall.agenda n (jobs xs)

def measured (t n : Nat) : List (Row bus) → List Allocation.Stream
  | [] => []
  | a::xs => a.readout t n :: measured (t+12) n xs

def startBack (t n d : Nat) := t+12*(n+2*d)+6
def startLoss (t n d : Nat) := t+12*d+12*n

def feedback : List (Row bus) → Taps
  | [] => fun _ => clear
  | a::_ => a.high

def Wired (full : Bool) (n : Nat) (meter : Chip bus) :
    List (Row bus) → Taps → Nat → Nat → Prop
  | [], src, t, m => Monitor meter.run src t m n
  | a::xs, src, t, m => Front a full src t n m ∧
      Back a (feedback xs) t n m (n+2*xs.length) ∧
      Wired full n meter xs a.out (t+12) (m-1)

def Heard (n : Nat) : List (Row bus) → Nat → List Nat → Prop
  | [], _, [] => True
  | a::xs, t, s::ts => (∃ j, Receipt a t n (n+2*xs.length) j s) ∧ Heard n xs (t+12) ts
  | _, _, _ => False

structure Outcome (full : Bool) (meter : Chip bus) (xs : List (Row bus))
    (z : Allocation.Stream) (t n d : Nat) (ts : List Nat) : Prop where
  loss : Alarm meter.run (startLoss t n xs.length) (d+Hall.loss n z (book n xs))
  paid : full → measured t n xs = awards n z (book n xs)
  heard : Heard n xs t ts
  series : Hall.Series n z (jobs xs) (prefs xs) ts
  le : Hall.head ts ≤ n
  ready : Date (feedback xs) (startBack t n xs.length) (Hall.head ts)

structure Space (xs : List (Row bus)) (z : Allocation.Stream) (n d m : Nat) : Prop where
  forward : endRow z n d + Hall.capacity (book n xs) + xs.length ≤ m
  final : n+d + Hall.capacity (book n xs) + xs.length < m
  backward : 3*n + 2*xs.length + 1 ≤ m

theorem cap (a : Row bus) (xs : List (Row bus)) (n : Nat) :
    Hall.capacity (book n (a::xs)) = (a.bids n).cap + Hall.capacity (book n xs) := by
  simp [Hall.capacity,book,Hall.agenda,jobs,Row.bids]

theorem Space.rest (room : Space (row::xs) z n d m) :
    Space xs ((row.bids n).out z) n (d+Allocation.short (row.bids n) z n) (m-1) := by
  obtain ⟨a,b,c⟩ := room
  rw [cap,List.length_cons] at a b
  rw [List.length_cons] at c
  constructor
  · rw [conservation]
    omega
  · unfold Allocation.short
    omega
  omega

theorem space (pos : 0 < n) (forward : 2*n + Hall.capacity (book n xs) + xs.length ≤ m)
    (backward : 3*n + 2*xs.length + 1 ≤ m) : Space xs z n 0 m := by
  refine ⟨?_,by omega,backward⟩
  unfold endRow
  omega

end Pinwheel.Collective.Mirror
