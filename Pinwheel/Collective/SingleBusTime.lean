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

def boardBit (b : Board) (x : Address) :=
  if b.drift = 13 then force x else x

def origin (x : Address) (b : Board) := 904 + 14 * packed x + b.path

def marker (x : Address) := 672 + 224 * digit x 4

def sample (x : Address) (b : Board) := marker x + b.lag 4 6 + 900

def readOffset (x : Address) (b : Board) := sample x b - (origin x b + b.lag 5 6)

def physical (k : Nat) :=
  2 * (k/28) + if 14 ≤ k%28 ∧ k%28 < 27 then 1 else 0

def cell (f : Table) (k : Nat) := f (owner (physical k))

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

theorem Board.label (ok : b.good) : boardBit b x = x := by
  have h := b.ordinary ok
  rw [boardBit,if_neg (by omega)]

theorem timing : sample x b = origin x b + b.lag 5 6 + 14 * slot x + b.drift := by
  have h := (address x).2.2.1
  have bound := b.room.2
  unfold sample marker origin Board.drift
  omega

theorem offset : readOffset x b = 14 * slot x + b.drift := by
  rw [readOffset,timing]
  omega

theorem address_range : readOffset x b < 896 := by
  rw [offset]
  have h := b.phase.1
  have m := (address x).2.1
  omega

theorem location (s u : Nat) (edge : u ≤ 13) :
    physical (14*s+u) = if u = 13 then 2*(s/2) else s := by
  unfold physical
  split <;> split <;> omega

theorem selected (f : Table) : cell f (readOffset x b) = f (boardBit b x) := by
  rw [cell,offset,location _ _ b.phase.1,boardBit]
  obtain ⟨_,_,_,a,c⟩ := address x
  split <;> simp only [a,c]

theorem valid (f : Table) (ok : b.good) : cell f (readOffset x b) = f x := by
  rw [selected,b.label x ok]

theorem discrepancy (f : Table) :
    cell f (readOffset x b) ≠ f x ↔
    b.lag 4 6 = 3 ∧ b.path + b.lag 5 6 = 0 ∧ f (force x) ≠ f x := by
  simp only [selected,boardBit,b.phase.2]
  split <;> grind

end Pinwheel.Collective.SingleBus
