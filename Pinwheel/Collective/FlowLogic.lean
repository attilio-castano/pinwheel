import Pinwheel.Collective.FlowChorus
import Pinwheel.Collective.FlowOrder

/-! Private scripts for simultaneous binary updates. Only slot six has
a varying public word. Any data site can volunteer there, with the
same truth table and without a second copy of its instruction. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type}

abbrev Table := Fin 16

def eval (f : Table) (x c : Bool) := f.val.testBit (x.toNat + 2*c.toNat)

def legal (short : Bool) (f : Table) :=
  !short || f.val % 4 == 2 || f.val == 15

structure Taps where
  early : List Nat
  late : List Nat

/-- One-based listening positions, early and late. Table 15 resets scratch. -/
def taps (short : Bool) (f : Table) : Taps :=
  if short then
    match f.val with
    | 2 => ⟨[5,8],[]⟩
    | 6 => ⟨[5,8],[6]⟩
    | 10 => ⟨[3,8],[]⟩
    | 14 => ⟨[3,8],[6]⟩
    | _ => ⟨[5],[]⟩
  else
    match f.val with
    | 0 => ⟨[5,14],[]⟩
    | 1 => ⟨[3,9,14],[6]⟩
    | 2 => ⟨[5,11,14],[12]⟩
    | 3 => ⟨[5,6,11,14],[7,12]⟩
    | 4 => ⟨[3,6,9,14],[7]⟩
    | 5 => ⟨[3,9,14],[]⟩
    | 6 => ⟨[5,11,14],[6,12]⟩
    | 7 => ⟨[5,11,14],[7,12]⟩
    | 8 => ⟨[5,9,14],[7]⟩
    | 9 => ⟨[5,9,14],[6]⟩
    | 10 => ⟨[3,11,14],[12]⟩
    | 11 => ⟨[3,6,11,14],[7,12]⟩
    | 12 => ⟨[5,6,9,14],[7]⟩
    | 13 => ⟨[5,9,14],[]⟩
    | 14 => ⟨[3,11,14],[6,12]⟩
    | _ => ⟨[5],[]⟩

def early : Pair := ⟨true,false⟩
def late : Pair := ⟨false,true⟩

structure Beat where
  slot : Nat
  fixed : Pair
  keep : Pair

def echo : Beat := ⟨6,empty,early⟩

def score (short : Bool) : List Beat :=
  [⟨1,empty,early⟩,⟨2,late,empty⟩,⟨3,early,late⟩,⟨4,empty,full⟩,⟨5,early,empty⟩,echo] ++
  if short then [⟨7,late,empty⟩,⟨8,early,empty⟩] else
    [⟨7,full,empty⟩,⟨8,late,empty⟩,⟨9,early,late⟩,⟨10,empty,full⟩,⟨11,early,empty⟩,
      ⟨12,full,empty⟩,⟨13,late,empty⟩,⟨14,early,empty⟩]

def listen (short : Bool) (f : Table) (u : Beat) : Pair :=
  ⟨(taps short f).early.contains u.slot,(taps short f).late.contains u.slot⟩

def word (c : Bool) (u : Beat) := if u.slot == 6 then (⟨c,c⟩ : Pair) else u.fixed

def speak (v : Offer) (u : Beat) := if u.slot == 6 then v else Offer.silent

def paid (x : Bool) (v : Offer) := if x then Offer.silent else v

def line (short : Bool) (f : Table) (v : Offer) (x c : Bool) (u : Beat) : Part :=
  ⟨speak v u,⟨word c u,u.keep,listen short f u⟩,speak (paid x v) u⟩

def initialBit (x : Bool) := if x then Phase.live else Phase.a4

def trace (short : Bool) (f : Table) (v : Offer) (x c : Bool) :=
  check (initialBit x) ((score short).map (line short f v x c))

set_option maxHeartbeats 1800000 in
theorem data_ok (short x c : Bool) (v : Offer) :
    ∀ f : Table, legal short f = true →
      let r := trace short f v x c
      r.valid = true ∧ hold r.finish = bitState (eval f x c) ∧
      r.relay = (paid x v != .silent).toNat := by
  cases short <;> cases v <;> cases x <;> cases c <;> decide +kernel

/-- One fixed speaker can serve at both times when they never coincide. -/
def fixed (double side : Bool) (u : Beat) : Offer :=
  if !side && u.fixed.left then .left
  else if side == double && u.fixed.right then .right else .silent

def leader (double side c : Bool) (u : Beat) : Part :=
  ⟨fixed double side u,⟨word c u,u.keep,empty⟩,fixed double side u⟩

def cost (double short side : Bool) :=
  if short then (if double then (if side then 2 else 3) else (if side then 0 else 5))
  else if side then 5 else 7

theorem leader_ok (double short side c : Bool) (h : (double || short) = true) :
    let r := check .live ((score short).map (leader double side c))
    r.valid = true ∧ r.finish = .live ∧ r.relay = cost double short side ∧ r.detector = 0 := by
  cases double <;> cases short <;> cases side <;> cases c <;> first | contradiction | decide +kernel

end Pinwheel.Collective.Flow.Logic
