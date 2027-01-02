import Std

/-! Six owners. The sign of an operand depends on which clock it moves.
Store each answer in the slot selected by the difference between the
marker and table. Count even the last tick restoring the first level. -/
namespace Pinwheel.Collective.SingleBus

abbrev Port := Fin 7
abbrev Address := Fin 64
abbrev Table := Address → Bool

structure Board where
  lag : Port → Port → Nat
  bound : ∀ i j, lag i j ≤ if i = 4 ∧ j = 6 then 3 else 2

def Board.good (b : Board) := b.lag 4 6 ≤ 2

def Board.path (b : Board) := b.lag 0 1 + b.lag 1 2 + b.lag 2 3 + b.lag 3 5

def Board.drift (b : Board) := 10 + b.lag 4 6 - (b.path + b.lag 5 6)

def digit (x : Address) (i : Nat) := x.val / 2^i % 2

def packed (x : Address) := x.val % 16 + 32 * digit x 5

def slot (x : Address) := 47 + 16 * digit x 4 - packed x

def owner (k : Nat) : Address := .ofNat 64 (k ^^^ 47)

def force (x : Address) : Address := .ofNat 64 (x.val ||| 1)

inductive Pitch
  | tight   -- 13 + 13 + 1
  | plain   -- 14 + 13 + 1
  | spare   -- 14 + 14 + 1
  deriving DecidableEq, Repr

namespace Pitch

def first : Pitch → Nat | tight => 13 | _ => 14
def width : Pitch → Nat | tight => 27 | plain => 28 | spare => 29

def size (q : Pitch) := 32*q.width

/-- Width is allowed to be odd. Split the bottom bit from the other
weights so the slot ordering is preserved with unequal halves. -/
def pos (q : Pitch) (k : Nat) := q.width*(k/2) + q.first*(k%2)
def move (q : Pitch) (j : Nat) := q.pos (2^j)

def mark : Pitch → Nat | spare => 680 | _ => 672
def beginAt : Pitch → Nat | spare => 920 | _ => 904
def listen (q : Pitch) := q.beginAt + q.pos 47 + 10 - q.mark
def release : Pitch → Nat | tight => 2416 | plain => 2480 | spare => 2544

def slip (q : Pitch) (x : Address) : Address :=
  match q with
  | tight => .ofNat 64 (x.val ^^^ 1)
  | plain => force x
  | spare => x

end Pitch

def boardBit (b : Board) (x : Address) (q : Pitch := .plain) :=
  if b.drift = 13 then q.slip x else x

def origin (x : Address) (b : Board) (q : Pitch := .plain) :=
  q.beginAt + q.pos (packed x) + b.path

def marker (x : Address) (q : Pitch := .plain) := q.mark + q.move 4 * digit x 4

def sample (x : Address) (b : Board) (q : Pitch := .plain) :=
  marker x q + b.lag 4 6 + q.listen

def readOffset (x : Address) (b : Board) (q : Pitch := .plain) :=
  sample x b q - (origin x b q + b.lag 5 6)

def physical (k : Nat) (q : Pitch := .plain) :=
  2 * (k/q.width) + if q.first ≤ k%q.width ∧ k%q.width < q.width-1 then 1 else 0

def cell (f : Table) (k : Nat) (q : Pitch := .plain) := f (owner (physical k q))

variable (x : Address) (b : Board)

theorem address : ∀ x : Address,
    packed x ≤ 47 ∧ slot x < 64 ∧ slot x + packed x = 47 + 16 * digit x 4 ∧
      owner (slot x) = x ∧ owner (2*(slot x/2)) = force x := by
  decide +kernel

theorem Board.room : b.path ≤ 8 ∧ b.path + b.lag 5 6 ≤ 10 := by
  have h := b.bound 0 1
  have i := b.bound 1 2
  have j := b.bound 2 3
  have k := b.bound 3 5
  have l := b.bound 5 6
  simp [path] at *
  omega

theorem Board.phase : b.drift ≤ 13 ∧ (b.drift = 13 ↔ b.lag 4 6 = 3 ∧ b.path + b.lag 5 6 = 0) := by
  have h := b.bound 4 6
  simp [drift] at *
  omega

theorem Board.ordinary (ok : b.good) : b.drift < 13 := by
  have h := b.phase
  unfold good at ok
  omega

theorem Board.label (ok : b.good) (q : Pitch := .plain) : boardBit b x q = x := by
  have h := b.ordinary ok
  rw [boardBit,if_neg (by omega)]

theorem align (q : Pitch) : ∀ x : Address,
    marker x q + q.listen = q.beginAt + q.pos (packed x) + q.pos (slot x) + 10 ∧
    q.pos (slot x) + 13 < q.size := by
  cases q <;> decide +kernel

theorem timing (q : Pitch := .plain) :
    sample x b q = origin x b q + b.lag 5 6 + q.pos (slot x) + b.drift := by
  have eq := (align q x).1
  have bound := b.room.2
  unfold sample origin Board.drift
  omega

theorem offset (q : Pitch := .plain) :
    readOffset x b q = q.pos (slot x) + b.drift := by
  rw [readOffset,timing x b q]
  omega

theorem address_range (q : Pitch := .plain) :
    readOffset x b q < q.size := by
  rw [offset x b q]
  have h := b.phase.1
  have m := (align q x).2
  omega

def destination (q : Pitch) (s : Nat) : Nat :=
  match q with
  | .tight => 2*(s/2) + (1-s%2)
  | .plain => 2*(s/2)
  | .spare => s

theorem location (q : Pitch) (s u : Nat) (edge : u ≤ 13) :
    physical (q.pos s+u) q = if u = 13 then destination q s else s := by
  have sum := Nat.div_add_mod s 2
  unfold physical
  split <;> split
  all_goals rcases (show s%2=0 ∨ s%2=1 by omega) with e|e
  all_goals cases q <;> simp only [Pitch.pos,Pitch.first,Pitch.width,destination,e] at * <;> omega

theorem substitute (q : Pitch) : ∀ y : Address, owner (destination q (slot y)) = q.slip y := by
  cases q <;> decide +kernel

theorem selected (f : Table) (q : Pitch := .plain) :
    cell f (readOffset x b q) q = f (boardBit b x q) := by
  rw [cell,offset x b q,location _ _ _ b.phase.1,boardBit]
  split <;> simp only [(address x).2.2.2.1,substitute]

theorem valid (f : Table) (ok : b.good) (q : Pitch := .plain) :
    cell f (readOffset x b q) q = f x := by
  rw [selected x b f q,b.label x ok q]

theorem discrepancy (f : Table) (q : Pitch := .plain) :
    cell f (readOffset x b q) q ≠ f x ↔
    b.lag 4 6 = 3 ∧ b.path + b.lag 5 6 = 0 ∧ f (q.slip x) ≠ f x := by
  simp only [selected x b f q,boardBit,b.phase.2]
  split <;> grind

end Pinwheel.Collective.SingleBus
