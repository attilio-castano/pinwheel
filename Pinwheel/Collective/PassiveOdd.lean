import Pinwheel.Collective.PassiveTally

/-! Test one role from each of two plans together. A hit leaves
an even number of roles on each side. A miss saves one plan,
which pays for the extra query identifying it. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {P : Trial p q → Prop} {r : Tree p q A} {z : Panel p q}
variable {m n' : Nat} {B : Type}
open Options (hits)
open Pooling (bit)
variable {xs ys : List (Fin q)} {d : Fin q} {i' : Fin p}
variable {u' v' : Panel p q → Nat}
variable {out : Nat → A}

noncomputable def mux (u : Trial p q) (left right : Panel p q → A) (z : Panel p q) :=
  if u z then left z else right z

noncomputable def rest (i : Fin p) (xs : List (Fin q)) (z : Panel p q) :=
  bit (group i xs z)

theorem Solves.mux {x y : Panel p q → A} (ok : P u)
    (a : Solves P x t k) (b : Solves P y t (k+1)) :
    Solves P (mux u x y) (t+1) (k+1) := by
  exact decideWith x y ok a b

theorem cross (i j : Fin p) (all : List.finRange q = a::xs) :
    (fun z => value (q := q) i z + value j z) =
    mux (fun z => available i a z ∧ available j a z) (fun z => rest i xs z + rest j xs z)
      (mux (fun z => ¬available i a z) (value j) (rest i xs)) := by
  funext z
  rw [value.roles,value.roles,all,group.cons,group.cons]
  by_cases left : available i a z <;> by_cases right : available j a z <;>
    simp [left,right,mux,rest,bit]

theorem partner (i j : Fin p) (odd : q = 2*m+1) (room : 2 ≤ m) :
    Solves Allowed (fun z => value (q := q) i z + value j z) q q := by
  cases all : List.finRange q
  · have h : (List.finRange q).length = q := by simp
    rw [all,List.length_nil] at h
    omega
  rename_i a xs
  have len : xs.length = 2*m := by
    have h : (List.finRange q).length = q := by simp
    rw [all,List.length_cons] at h
    omega
  have base (i : Fin p) : Solves Allowed (rest i xs) m m := (group.pairs i len).map bit
  rw [cross i j all]
  let u : Trial p q := fun z => ¬available i a z
  have pos : Allowed u := by
    obtain ⟨c,eq⟩ := absent.high i a
    unfold u
    rw [eq]
    exact Allowed.all c
  have short : Solves Allowed (mux u (value j) (rest i xs)) (2*m) (2*m+1) := by
    have yes := (value.mixed (q := q) (k := m) j (by omega) (by omega)).more
      (n := 2*m-1) (m := 2*m) (by omega) (by omega)
    have no := (base i).more (n := 2*m-1) (m := 2*m+1) (by omega) (by omega)
    have result := Solves.mux pos yes no
    rwa [show 2*m-1+1 = 2*m by omega] at result
  have long := ((base i).plus (base j)).more (n := 2*m) (m := 2*m) (by omega) (by omega)
  exact (Solves.mux (absent.both i j a a) long short).more (by omega) (by omega)

end Pinwheel.Collective.Passive
