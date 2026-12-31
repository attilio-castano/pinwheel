import Pinwheel.Collective.ColorsProjection

/-! Choose the unique offer active on the first flag of a contributing
block. One of the other two must be active on the second. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {p h : Nat}

def Leads (w : Word n) (x : SetOf n) := pulse (read w x) 1 = true

theorem Complete.rotate (t : Complete F i j l) : Complete F j l i := by
  refine ⟨t.b,t.c,t.a,t.bc,by rw [unites]; exact t.ab,by rw [unites]; exact t.ac,?_⟩
  apply Eq.trans _ t.fullSet
  funext p
  simp [unite,Bool.or_left_comm,Bool.or_comm]

theorem Complete.covers (t : Complete F i j l) (h : Separates k F w)
    (pos : 0 < p) (le : p ≤ w.length) :
    pulse (read w i) p = true ∨ pulse (read w j) p = true ∨ pulse (read w l) p = true := by
  have top : pulse (read w full) p = true := by rw [h.1.2.1,signalRun]; omega
  rwa [← t.fullSet,pulseUnion,pulseUnion,Bool.or_eq_true,Bool.or_eq_true] at top

theorem Complete.leader (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w) :
    ∃ x y z, Complete F x y z ∧ Leads w x := by
  have len := (h.rich hk t.ab).long
  rw [width] at len
  rcases t.covers h (p := 1) (by omega) (by omega) with first | second | third
  · exact ⟨_,_,_,t,first⟩
  · exact ⟨_,_,_,t.rotate,second⟩
  exact ⟨_,_,_,t.rotate.rotate,third⟩

theorem startAlone (hk : 3 ≤ k) (a : Short k (read w i)) (b : Short k (read w j))
    (together : Rich k (read w (unite i j))) (first : Leads w i) : pulse (read w j) 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  exact Rise.conflict hk a b together (p := 0) ⟨rfl,first⟩ ⟨rfl,bad⟩

theorem Complete.late (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) : pulse (read w (unite j l)) 1 = false := by
  rw [pulseUnion,startAlone hk (h.cheap t.a) (h.cheap t.b) (h.rich hk t.ab) first,
    startAlone hk (h.cheap t.a) (h.cheap t.c) (h.rich hk t.ac) first]
  rfl

theorem Complete.second (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) : pulse (read w (unite j l)) 2 = true := by
  have yes (x) : pulse (read w (unite i x)) 1 = true := bigger w (Five.left _ _) _ first
  have a := ((h.cheap t.a).pair hk (p := 0) ⟨rfl,first⟩).2
  have b := (h.rich hk t.ab).front hk (yes j) 3 (by omega) (by omega)
  have c := (h.rich hk t.ac).front hk (yes l) 3 (by omega) (by omega)
  rw [pulseUnion,a,Bool.false_or] at b c
  cases eq : pulse (read w (unite j l)) 2
  · rw [pulseUnion,Bool.or_eq_false_iff] at eq
    exact (Rise.conflict hk (h.cheap t.b) (h.cheap t.c) (h.rich hk t.bc)
      (p := 2) ⟨eq.1,b⟩ ⟨eq.2,c⟩).elim
  rfl

theorem Complete.fromFirst (hk : 3 ≤ k) (t : Complete F i j l) (h : Separates k F w)
    (first : Leads w i) (count : turns k w full = d) :
    w.length = (k+1)*d+2 ∧
      ∃ b, 1 ≤ b ∧ b ≤ d ∧ Holes (read w (unite j l)) 1 ((k+1)*b+2) := by
  have fee : laps k 0 (read w (unite j l)) = d := by
    change turns k w (unite j l) = d
    rw [h.2 _,t.bc,if_pos rfl,count]
  have back := (h.rich hk t.bc).back hk (t.late hk h first) (t.second hk h first) fee
  rwa [width] at back

end Pinwheel.Collective.Colors
