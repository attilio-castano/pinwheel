import Pinwheel.Collective.MeetingPrice

/-! One gate per rotation and one per bridge. The stored sets are read
in physical order. Absolute time carries their logical addresses. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}
variable {I : Type}

structure Rail (m n : Nat) where
  a : Set m
  b : Set n

def Rail.flip (r : Rail m n) : Rail n m := ⟨r.b,r.a⟩

def Rail.Holds (r : Rail m n) (t : Nat) (x : Set m) :=
  (∀ i, r.a i ↔ x (addr t i)) ∧ ∀ j, ¬r.b j

def multiply (x y : Table m n) (u : Set m) : Set n :=
  fun v => ∃ i, y v i ∧ x v i ∧ u i

namespace Layout

def emit (g : Layout m n I) (f : Nat) (x : Table m n) (j : Nat) (i : I) :=
  g.active i j ∧ x (addr (f+j) (g.b i)) (addr (f+j) (g.a i))

def turn (g : Layout m n I) (keep : Prop) (sel : I → Prop) (r : Rail m n) : Rail m n :=
  ⟨fun i => keep ∧ r.a (addr 1 i),
   fun v => r.b (addr 1 v) ∨ ∃ i, g.b i = addr 1 v ∧ sel i ∧ r.a (g.a i)⟩

def drive (g : Layout m n I) (f h : Nat) (x y : Table m n) (r : Rail m n) :
    Nat → Rail m n
  | 0 => r
  | j+1 =>
    g.turn (j+1 < h) (fun i => g.emit f x j i ∧ g.emit f y j i) (drive g f h x y r j)

def reached (g : Layout m n I) (f : Nat) (x y : Table m n) (u : Set m)
    (j : Nat) (v : Fin n) :=
  ∃ i a, a < j ∧ g.active i a ∧ addr (f+a) (g.b i) = v ∧
    y v (addr (f+a) (g.a i)) ∧ x v (addr (f+a) (g.a i)) ∧ u (addr (f+a) (g.a i))

variable {g : Layout m n I} {r : Rail m n} {u : Set m} {x y : Table m n}

theorem next (t : Nat) (i : Fin n) : addr t (addr 1 i) = addr (t+1) i := by
  rw [addr.add,Nat.add_comm]

theorem drive.sender (start : r.Holds f u) (lt : j < h) (i : Fin m) :
    (g.drive f h x y r j).a i ↔ u (addr (f+j) i) := by
  induction j generalizing i
  · exact start.1 _
  rename_i j ih; rw [drive,turn]; simp only [lt,true_and]
  rw [ih (by omega),next,Nat.add_assoc]

theorem drive.off (pos : 0 < h) (i : Fin m) : ¬(g.drive f h x y r h).a i := by
  cases h
  · contradiction
  rw [drive,turn]; exact fun hit => Nat.lt_irrefl _ hit.1

theorem reached.succ {v : Fin n} :
    g.reached f x y u (j+1) v ↔ g.reached f x y u j v ∨
    ∃ i, g.active i j ∧ addr (f+j) (g.b i) = v ∧ y v (addr (f+j) (g.a i)) ∧
      x v (addr (f+j) (g.a i)) ∧ u (addr (f+j) (g.a i)) := by
  constructor
  · rintro ⟨i,a,lt,ok⟩; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|early
    · exact Or.inr ⟨i,ok⟩
    exact Or.inl ⟨i,_,early,ok⟩
  rintro (⟨i,a,lt,ok⟩|⟨i,ok⟩)
  · exact ⟨i,a,by omega,ok⟩
  exact ⟨i,j,by omega,ok⟩

theorem drive.receiver (start : r.Holds f u) (le : j ≤ h) (v : Fin n) :
    (g.drive f h x y r j).b v ↔ g.reached f x y u j (addr (f+j) v) := by
  induction j generalizing v
  · exact iff_of_false (start.2 _) (by simp [reached])
  rename_i j ih; rw [drive,turn,reached.succ]
  simp only [ih (by omega),next,Nat.add_assoc]
  apply or_congr Iff.rfl
  apply exists_congr; intro i
  rw [sender start le]
  have line : addr (f+j) (g.b i) = addr (f+(j+1)) v ↔ g.b i = addr 1 v := by
    rw [← Nat.add_assoc,← next]; exact (addr.inj _).eq_iff
  rw [line]
  by_cases hit : g.b i = addr 1 v
  · simp only [emit,hit,next,Nat.add_assoc]; grind
  simp [hit]

theorem Covers.reached (full : g.Covers h) (f : Nat) (x y : Table m n)
    (u : Set m) (v : Fin n) : g.reached f x y u h v ↔ multiply x y u v := by
  constructor
  · rintro ⟨i,j,_,_,_,term⟩; exact ⟨_,term⟩
  rintro ⟨a,term⟩; obtain ⟨i,j,lt,on,eq⟩ := full.phase f a v
  have left : addr (f+j) (g.a i) = a := congrArg Prod.fst eq
  have right : addr (f+j) (g.b i) = v := congrArg Prod.snd eq
  exact ⟨i,j,lt,on,right,by rw [left]; exact term⟩

theorem Covers.product (full : g.Covers h) (pos : 0 < h) (start : r.Holds f u)
    (x y : Table m n) :
    (g.drive f h x y r h).flip.Holds (f+h) (multiply x y u) := by
  exact ⟨fun i => (drive.receiver start (Nat.le_refl _) _).trans (full.reached _ _ _ _ _),drive.off pos⟩

theorem necessary (ok : ∀ u : Set m, ∀ x y : Table m n,
    (g.drive 0 h x y ⟨u,fun _ => False⟩ h).flip.Holds h (multiply x y u)) :
    g.Covers h := by
  intro a b
  let x : Table m n := fun v i => v = b ∧ i = a
  let u : Set m := fun _ => True
  have cold : Rail.Holds ⟨u,fun _ : Fin n => False⟩ 0 u := ⟨fun _ => Iff.rfl, fun _ z => z⟩
  obtain ⟨i,eq⟩ := addr.reaches h b
  have signal := ((ok u x x).1 i).mpr (by rw [eq]; exact ⟨a,⟨rfl,rfl⟩,⟨rfl,rfl⟩,trivial⟩)
  have val := (drive.receiver (x := x) (y := x) (g := g) cold (Nat.le_refl h) i).mp signal
  obtain ⟨k,t,lt,isOn,head,⟨out,source⟩,_⟩ := val
  rw [Nat.zero_add] at head source
  exact ⟨k,t,lt,isOn, Prod.ext source (head.trans out)⟩

end Layout

end Pinwheel.Collective.Meeting
