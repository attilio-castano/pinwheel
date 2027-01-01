import Pinwheel.Collective.InhibitClear

/-! Two possible presentations per relay. Two renewable phases per side. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot)

variable {a t n j : Nat} {p : Program} {h : Execution a p}

inductive Offer where
  | silent | left | right
  deriving Repr, DecidableEq

inductive Phase where
  | live | a4 | a5 | b6 | b7
  deriving Repr, DecidableEq

structure Pair where
  left : Bool
  right : Bool
  deriving Repr, DecidableEq

def due : Phase → Nat
  | .live => 0
  | .a4 => 4
  | .a5 => 5
  | .b6 => 6
  | .b7 => 7

def off (s : Phase) := s != .live

def point (s : Phase) := if off s then arc detector (due s) else idle

def state (s : Phase) (r : Offer) := if off s then Offer.silent else r

def key (r : Offer) (j : Nat) :=
  (j == 0 && r == .left) || (j == 2 && r == .right)

def sample (r : Offer) (j : Nat) : Letter := ⟨key r j,true⟩

def pulse (r : Offer) (j : Nat) :=
  (r == .left && (j == 4 || j == 5)) || (r == .right && (j == 6 || j == 7))

def marker (c : Pair) (j : Nat) := (j == 5 && c.left) || (j == 7 && c.right)

def gate (f c : Pair) (j : Nat) :=
  marker c j || (f.left && (j == 4 || j == 5)) || (f.right && (j == 6 || j == 7))

def drive (d : Pair) (j : Nat) := (j == 4 && d.left) || (j == 6 && d.right)

def check (f c d : Pair) (j : Nat) : Letter := ⟨gate f c j,drive d j⟩

def trace (s next : Phase) (j : Nat) :=
  (off s && decide (j ≤ due s+1)) || (off next && decide (due next+4 ≤ j))

/-- f gives the two votes. c selects the renewal markers. d selects
the votes which suppress this participant. -/
def update (s : Phase) (f c d : Pair) : Phase :=
  match s with
  | .live => if f.left && d.left then .a4 else if f.right && d.right then .b6 else .live
  | .a4 => if f.left then .a4 else if c.left then .a5
           else if f.right && d.right then .b6 else .live
  | .a5 => if f.left || c.left then .a5 else if f.right then .b6 else .live
  | .b6 => if f.right then .b6 else if c.right then .b7 else .live
  | .b7 => if f.right || c.right then .b7 else .live

theorem relay_table (r : Offer) :
    Inhibit.run relay idle (slot (sample r)) = ⟨idle,(r != .silent).toNat,slot (pulse r)⟩ := by
  cases r <;> decide +kernel

set_option maxHeartbeats 1800000 in
theorem detector_table (s : Phase) (f c d : Pair) :
    Inhibit.run detector (point s) (slot (check f c d)) =
      ⟨point (update s f c d),(off (update s f c d)).toNat,slot (trace s (update s f c d))⟩ := by
  rcases f with ⟨x,y⟩
  rcases c with ⟨a,b⟩
  rcases d with ⟨u,v⟩
  cases s <;> cases x <;> cases y <;> cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel

theorem both (s : Phase) (on : On detector h t (point s) n) :
    out h t = off s ∧ out h (t+2) = off s := by
  have a := Inhibit.out_pin on.now
  have b : (h.state (t+2)).pins = pin (detector.releases (point s).due) := on.live.2.2.2.2.2
  rw [a,Inhibit.out_pin b]
  cases s <;> decide +kernel

end Pinwheel.Collective.Duplex
