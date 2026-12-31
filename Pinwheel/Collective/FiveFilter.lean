import Pinwheel.Collective.FiveBook

/-! Represent the available columns as a nine-bit set. Each
comparison accepts a subset of 00, 01 and 11. A table with eight
entries expands this subset to the corresponding set of columns. -/
namespace Pinwheel.Collective.Five

open Colors

variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}
variable {i j d : Nat} {t : Fin 9} {s u : Bool}

def casesOf (a b c : Nat) :=
  a <<< 9 ||| b <<< 18 ||| (a+b) <<< 27 ||| c <<< 36 |||
  (a+c) <<< 45 ||| (b+c) <<< 54 ||| (a+b+c) <<< 63

def middle := casesOf 1 254 256

def upper : Slot → Nat := trio
  (casesOf 127 128 256) (casesOf 191 64 256) (casesOf 239 16 256)

def lowerSide : Slot → Nat := trio
  (casesOf 1 170 340) (casesOf 1 102 408) (casesOf 1 30 480)

def allows (k : Fin 8) (s u : Bool) :=
  k.val.testBit (s.toNat+u.toNat)

def pick (mask : Nat) (k : Fin 8) := mask >>> (9*k.val)

theorem middleBit (k : Fin 8) (t : Fin 9) :
    (pick middle k).testBit t.val =
    allows k (level (column t) true none) (level (column t) false none) := by
  revert k t
  decide +kernel

theorem upperBit (i : Slot) (k : Fin 8) (t : Fin 9) :
    (pick (upper i) k).testBit t.val =
    allows k (level (column t) true none) (level (column t) true (some i)) := by
  revert i k t
  decide +kernel

theorem lowerBit (i : Slot) (k : Fin 8) (t : Fin 9) :
    (pick (lowerSide i) k).testBit t.val =
    allows k (level (column t) false (some i)) (level (column t) false none) := by
  revert i k t
  decide +kernel

/-- Three bits for a possible suffix, three for a tight one. -/
structure Filter where
  data : Nat

namespace Filter

variable {f : Filter}

def codeAt (f : Filter) (i j : Nat) (strict : Bool) : Fin 8 :=
  ⟨(f.data >>> (6*(64*i+j)+3*strict.toNat)) % 8,by omega⟩

def keeps (p : Machine) (f : Filter) (i j : Nat) (s u : Bool) :=
  (live p i j s u → allows (f.codeAt i j false) s u = true) ∧
  (tight p i j s u → allows (f.codeAt i j true) s u = true)

def Covers (p : Machine) (f : Filter) :=
  ∀ i j : Fin 64,
    keeps p f i.val j.val false false ∧
    keeps p f i.val j.val false true ∧
    keeps p f i.val j.val true true

def spoke (f : Filter) (x : State) (i : Slot) :=
  pick (upper i) (f.codeAt (x.atSlot true none) (x.atSlot true (some i)) true) &&&
  pick (lowerSide i) (f.codeAt (x.atSlot false (some i)) (x.atSlot false none) true)

def possible (f : Filter) (x : State) :=
  pick middle (f.codeAt (x.atSlot true none) (x.atSlot false none) false) &&&
  f.spoke x 0 &&& f.spoke x 1 &&& f.spoke x 2

theorem coversPair (safe : Covers p f) (a : i < 64) (b : j < 64)
    (le : (u && s) = s) : keeps p f i j s u := by
  obtain ⟨ll,lh,hh⟩ := safe ⟨i,a⟩ ⟨j,b⟩
  cases s <;> cases u <;> first | assumption | contradiction

theorem small (d : Nat) (s i) : (unpack d).atSlot s i < 64 := by
  exact Nat.mod_lt _ (by decide)

theorem present (safe : Covers p f) (h : eligible p (unpack d) (column t)) :
    (f.possible (unpack d)).testBit t.val = true := by
  have root := (coversPair safe (small d true none) (small d false none)
    (endsLevel (column t))).1 h.1
  have side (i : Slot) : (f.spoke (unpack d) i).testBit t.val = true := by
    rw [spoke,Nat.testBit_and,upperBit,lowerBit,Bool.and_eq_true]
    exact ⟨(coversPair safe (small d true none) (small d true (some i))
      (highLevel (column t) (some i))).2 (h.2 i).1,
      (coversPair safe (small d false (some i)) (small d false none)
      (lowLevel (column t) (some i))).2 (h.2 i).2⟩
  simp [possible,Nat.testBit_and,middleBit,side,root]

end Filter

end Pinwheel.Collective.Five
