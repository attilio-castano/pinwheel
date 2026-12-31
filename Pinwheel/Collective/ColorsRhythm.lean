import Pinwheel.Collective.ColorsRoles

/-! In an interval covered by each of three pairs, every three
consecutive positions use the entire allowance of all three low rows. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {p h : Nat}

def Covered (w : Word n) (i j l : SetOf n) (p : Nat) :=
  pulse (read w (unite i j)) p = true ∧ pulse (read w (unite i l)) p = true ∧
  pulse (read w (unite j l)) p = true

def Inside (w : Word n) (i j l : SetOf n) (h : Nat) :=
  ∀ p, 2 ≤ p → p ≤ h → Covered w i j l p

theorem Covered.others (atP : Covered w i j l p) (off : pulse (read w i) p = false) :
    pulse (read w j) p = true ∧ pulse (read w l) p = true := by
  obtain ⟨a,b,_⟩ := atP
  simpa [pulseUnion,off] using And.intro a b

theorem forceNext (hk : 3 ≤ k) (a : Short k (read w i)) (b : Short k (read w j))
    (c : Short k (read w l)) (all : Inside w i j l h) (start : Rise (read w i) p)
    (room : p+4 ≤ h) : Rise (read w i) (p+3) := by
  have zero := (a.pair hk start).2
  refine ⟨zero,?_⟩
  cases eq : pulse (read w i) (p+4)
  · obtain ⟨x,y⟩ := (all (p+3) (by omega) (by omega)).others zero
    obtain ⟨u,v⟩ := (all (p+4) (by omega) room).others eq
    have r := (b.starts hk x u).1
    have s := (c.starts hk y v).1
    have both := (all (p+2) (by omega) (by omega)).2.2
    simp [pulseUnion,r,s] at both
  rfl

theorem rhythm (hk : 3 ≤ k) (a : Short k (read w i)) (b : Short k (read w j))
    (c : Short k (read w l)) (all : Inside w i j l h) (start : pulse (read w i) 1 = true)
    (room : p+1 ≤ h) (phase : p % 3 = 0) : Rise (read w i) p := by
  induction p using Nat.strongRecOn
  rename_i p ih
  by_cases eq : p = 0
  · subst p
    exact ⟨rfl,start⟩
  have prior := ih (p-3) (by omega) (by omega) (by omega)
  have step := forceNext hk a b c all prior (by omega)
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ p)] at step

theorem Short.last (hk : 3 ≤ k) (a : Short k u) (len : u.length = h+2)
    (yes : pulse u (h+2) = true) : pulse u (h+1) = true := by
  rcases a.around hk (p := h+1) yes with ⟨_,bad,_⟩ | p
  · have late : u[h+2]? = none := List.getElem?_eq_none (by omega)
    change u[h+2]?.getD false = true at bad
    rw [late] at bad
    contradiction
  exact p.1

theorem rhythmEnd (hk : 3 ≤ k) (a : Short k (read w i)) (b : Short k (read w j))
    (c : Short k (read w l)) (all : Inside w i j l h) (start : pulse (read w i) 1 = true)
    (len : w.length = h+2) (last : pulse (read w i) (h+2) = true) : h%3 = 0 := by
  have prior := a.last hk (by rw [width,len]) last
  by_cases cut : h%3 = 1
  · have up := rhythm hk a b c all start (p := h-1) (by omega) (by omega)
    have bad := (a.pair hk up).2
    rw [show h-1+3 = h+2 by omega,last] at bad
    contradiction
  by_cases end2 : h%3 = 2
  · have up := rhythm hk a b c all start (p := h-2) (by omega) (by omega)
    have bad := (a.pair hk up).2
    rw [show h-2+3 = h+1 by omega,prior] at bad
    contradiction
  omega

end Pinwheel.Collective.Colors
