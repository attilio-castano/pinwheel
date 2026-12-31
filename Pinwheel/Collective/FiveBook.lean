import Pinwheel.Collective.FiveColumns

/-! Edges carry proposed destinations. They must match the actual
successor on every eligible column, regardless of the choice of storage. -/
namespace Pinwheel.Collective.Five

open Colors

variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}

/-- A row occupies 229 bits. Eight labels of six bits each, a bit
for strict increase and nine links of seventeen bits plus three
bits specifying the renaming to take before using a link. -/
structure Book where
  size : Nat
  row : Nat → Nat

def unpack (d : Nat) : State where
  atSlot s i := (d >>> (24*s.toNat+6*(i.elim 0 fun j => j.val+1))) % 64
  spent := d.testBit 48

def target (d : Nat) (t : Fin 9) := (d >>> (49+20*t.val)) % 131072

def route (d : Nat) (t : Fin 9) : Fin 6 := ⟨(d >>> (66+20*t.val)) % 8 % 6,by omega⟩

namespace Book

variable {b : Book} {i j n : Nat} {t : Fin 9}

def member (b : Book) (x : State) :=
  ∃ i, i < b.size ∧ unpack (b.row i) = x

def first (b : Book) :=
  decide (0 < b.size) && agree (unpack (b.row 0)) initial

def edge (b : Book) (p : Machine) (d : Nat) (t : Fin 9) :=
  !decide (eligible p (unpack d) (column t)) ||
    (decide (target d t < b.size) &&
      agree (unpack (b.row (target d t)))
        (rename (route d t) (change p (unpack d) (column t))))

def Portion (b : Book) (p : Machine) (i n : Nat) :=
  ∀ j : Fin n, i+j.val < b.size →
    (!agree (unpack (b.row (i+j.val))) lose) = true ∧
    ∀ t : Fin 9, b.edge p (b.row (i+j.val)) t = true

theorem double (a : b.Portion p i n) (c : b.Portion p (i+n) n) :
    b.Portion p i (n*2) := by
  intro t h
  by_cases small : t.val < n
  · exact a ⟨t.val,small⟩ h
  have eq : i+t.val = i+n+(t.val-n) := by omega
  rw [eq] at h ⊢
  exact c ⟨t.val-n,by omega⟩ h

theorem follows (h : b.edge p i t)
    (ok : eligible p (unpack i) (column t)) :
    ∃ r, b.member (rename r (change p (unpack i) (column t))) := by
  simp [edge,ok] at h
  exact ⟨route i t,target i t,h.1,equal h.2⟩

theorem whole (base : b.first) (n : Nat) (le : b.size ≤ n) (rows : b.Portion p 0 n) :
    Closed p b.member := by
  have valid (i : Nat) (h : i < b.size) :
      (!agree (unpack (b.row i)) lose) = true ∧
      ∀ t : Fin 9, b.edge p (b.row i) t = true := by
    simpa using rows ⟨i,by omega⟩ (by simp [h])
  constructor
  · simp [first] at base
    exact ⟨0,base.1,equal base.2⟩
  · rintro _ ⟨i,h,rfl⟩ loseHere
    have no := (valid i h).1
    simp [badReturn loseHere] at no
  rintro _ ⟨i,h,rfl⟩ g ok
  obtain ⟨t,rfl⟩ := named g
  exact follows ((valid i h).2 t) ok

end Book

end Pinwheel.Collective.Five
