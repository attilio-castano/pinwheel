import Pinwheel.Collective.MeetingOrbit

/-! A stationary bridge joins two physical heads. Windowing the last
lane prevents duplicate encounters even with an incomplete final strip. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}

structure Layout (m n : Nat) (I : Type) where
  a : I → Fin m
  b : I → Fin n
  active : I → Nat → Prop

namespace Layout

def flip (g : Layout m n I) : Layout n m I := ⟨g.b,g.a,g.active⟩

def pair (g : Layout m n I) (t : Nat) (i : I) := (addr t (g.a i),addr t (g.b i))

def Covers (g : Layout m n I) (h : Nat) :=
  ∀ x : Fin m, ∀ y : Fin n, ∃ i j, j < h ∧ g.active i j ∧ g.pair j i = (x,y)

def Once (g : Layout m n I) (h : Nat) :=
  ∀ i j i' j', j < h → j' < h → g.active i j → g.active i' j' →
    g.pair j i = g.pair j' i' → i = i' ∧ j = j'

variable {g : Layout m n I}

theorem Covers.flip (full : g.Covers h) : g.flip.Covers h := by
  intro x y; obtain ⟨i,j,lt,ok,eq⟩ := full y x
  exact ⟨i,j,lt,ok,congrArg Prod.swap eq⟩

theorem Once.flip (unique : g.Once h) : g.flip.Once h := by
  intro i j a b x y f w eq; exact unique _ _ _ _ x y f w (congrArg Prod.swap eq)

theorem pair.shift (g : Layout m n I) (t j : Nat) (i : I) :
    g.pair (t+j) i = (addr t (g.pair j i).1,addr t (g.pair j i).2) := by
  simp [pair,addr.add,Nat.add_comm]

theorem Covers.phase (full : g.Covers h) (t : Nat) (x : Fin m) (y : Fin n) :
    ∃ i j, j < h ∧ g.active i j ∧ g.pair (t+j) i = (x,y) := by
  obtain ⟨u,rfl⟩ := addr.reaches t x; obtain ⟨v,rfl⟩ := addr.reaches t y
  obtain ⟨i,j,lt,on,eq⟩ := full u v
  exact ⟨i,j,lt,on,by rw [pair.shift,eq]⟩

theorem Once.phase (unique : g.Once h) (t : Nat) {i a : I}
    (lt : j < h) (short : b < h) (p : g.active i j) (q : g.active a b)
    (same : g.pair (t+j) i = g.pair (t+b) a) : i = a ∧ j = b := by
  rw [pair.shift,pair.shift g t b] at same
  exact unique i j a b lt short p q (Prod.ext (addr.inj t (congrArg Prod.fst same))
    (addr.inj t (congrArg Prod.snd same)))

abbrev Index (m n k : Nat) := Fin (m.gcd n) × Fin k

def blocks (m n k h : Nat) [NeZero m] [NeZero n] : Layout m n (Index m n k) :=
  ⟨fun i => Fin.ofNat m (h*i.2.val),
   fun i => Fin.ofNat n (h*i.2.val+i.1.val),
   fun i j => h*i.2.val+j < m.lcm n⟩

variable [NeZero m] [NeZero n]

theorem blocks.pair {i : Index m n k} (on : (blocks m n k h).active i j) :
    (blocks m n k h).pair j i = spot (m := m) (n := n) (i.1,⟨h*i.2.val+j,on⟩) := by
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_add_mod _ _ _
  change ((h*i.2.val+i.1.val)%n+j)%n = (h*i.2.val+j+i.1.val)%n
  rw [Nat.mod_add_mod,Nat.add_right_comm]

theorem blocks.cover (positive : 0 < h) (fit : m.lcm n ≤ k*h) :
    (blocks m n k h).Covers h := by
  intro x y; obtain ⟨⟨c,z⟩,eq⟩ := spot.complete x y
  let i : Index m n k := (c,⟨z.val/h,(Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_lt_of_le z.isLt fit)⟩)
  have on : (blocks m n k h).active i (z.val%h) := by
    change h*(z.val/h)+z.val%h < m.lcm n; rw [Nat.div_add_mod]; exact z.isLt
  refine ⟨i,_,Nat.mod_lt _ positive,on,?_⟩; rw [blocks.pair on, ← eq]
  exact congrArg spot (Prod.ext rfl (Fin.ext (Nat.div_add_mod _ _)))

theorem blocks.once (k h : Nat) : (blocks m n k h).Once h := by
  intro i j a b lt short p q eq; rw [blocks.pair p,blocks.pair q] at eq
  have same := spot.inj eq
  have index : h*i.2.val+j = h*a.2.val+b := congrArg (fun z => z.2.val) same
  have d := congrArg (fun x => x/h) index
  rw [Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) lt), Nat.div_eq_of_lt lt,
    Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) lt), Nat.div_eq_of_lt short] at d
  have right : i.2 = a.2 := Fin.ext (by omega); rw [right] at index
  have fst : i.1 = a.1 := congrArg (fun t : Ticket m n => t.1) same
  exact ⟨Prod.ext fst right,by omega⟩

end Layout

end Pinwheel.Collective.Meeting
