import Pinwheel.Collective.TallyLine

/-! Dimension both starts independently of the votes and include one final hit on each. -/
namespace Pinwheel.Collective.Tally

open Histogram Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p}
variable {w : List Mask} {u : List Bool} {xs : List Slot}
open Cycle (Profile hits act)
open Feedback.Drain (Fell)
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lists : I → List Slot} {r : Fin 256}
variable {k c e u₀ b l m : Nat} {z : Program} {y : Execution a z}

def lengthC (k g : Nat) := k*g+1
def lengthE (k g : Nat) := (k+1)/2*g+1

def stop (t p n bill : Nat) := t+p*(n-bill)
def readBill (t p n u : Nat) : Int := (n : Int)-((u-t)/p : Nat)

theorem boundedSlots (w : List Mask) (xs : List Slot) :
    hits 4 0 (scan w xs) ≤ w.length*xs.length ∧
    hits 8 0 (scan w xs) ≤ (w.length+1)/2*xs.length := by
  induction xs
  · simp [scan,hits]
  rename_i x xs ih
  have hi := within (w.map (select x))
  have count := List.count_le_length (a := true) (l := w.map (select x))
  rw [List.length_map] at hi count
  have c := four (w.map (select x))
  have e := eight (w.map (select x))
  rw [show scan w (x::xs) = waveform (w.map (select x)) ++ scan w xs from rfl,
    Cycle.hits_append,Cycle.hits_append,c.2,e.2,List.length_cons,Nat.mul_succ,Nat.mul_succ]
  unfold C at c
  omega

theorem reserves (w : List Mask) (xs : List Slot) :
    hits 4 0 (scan w xs) < lengthC w.length xs.length ∧
    hits 8 0 (scan w xs) < lengthE w.length xs.length := by
  have := boundedSlots w xs
  unfold lengthC lengthE
  omega

theorem settled (pos : 0 < m) (fit : b < n) :
    readBill t m n (stop t m n b) = b := by
  unfold readBill stop
  rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pos]
  omega

end Pinwheel.Collective.Tally
