import Pinwheel.Collective.PassiveFrontier

/-! A failed cross leaves at most one live plan. Pool its two
possible first roles as a single input in the next question. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
open Options (hits)
open Pooling (bit)
variable {p n m t k : Nat} {i j h : Fin p} {z : Panel p 3}

def live (i : Fin p) : Trial p 3 := available i 0

def bothEmpty (i j : Fin p) : Pattern p 3 :=
  fun l => ⟨fun _ _ => False, fun a _ => (l = i ∨ l = j) ∧ a = 0⟩

def eitherRole (i j : Fin p) : Trial p 3 := fun z => live i z ∨ live j z

noncomputable def pair (i : Fin p) := rest (q := 3) i [1,2]

noncomputable def remaining (i j : Fin p) :=
  mux (fun z => ¬live i z) (pair j) (pair i)

noncomputable def menu (i j h : Fin p) :=
  mux (fun z => live i z ∧ live j z)
    (fun z => pair i z + pair j z + value h z)
    (mux (fun z => eitherRole i j z ∧ live h z)
      (fun z => remaining i j z + pair h z)
      (mux (fun z => ¬eitherRole i j z) (value h) (remaining i j)))

theorem pool (i j : Fin p) :
    land (bothEmpty i j) = fun z => ¬eitherRole i j z := by
  funext z
  apply propext
  constructor
  · intro no
    rintro (⟨b,on⟩|⟨b,on⟩)
    · exact (no i 0 b).2 ⟨Or.inl rfl,rfl⟩ on
    exact (no j 0 b).2 ⟨Or.inr rfl,rfl⟩ on
  intro no k a b
  refine ⟨False.elim,?_⟩
  rintro ⟨rfl|rfl,rfl⟩ on
  · exact no (.inl ⟨b,on⟩)
  exact no (.inr ⟨b,on⟩)

theorem pairCost (i : Fin p) : Solves Allowed (pair i) 1 1 := by
  exact (group.pairs (q := 3) i (k := 1) (xs := [1,2]) rfl).map bit

theorem valueCost (i : Fin p) : Solves Allowed (value (q := 3) i) 2 1 := by
  exact value.mixed (q := 3) (k := 1) i (by decide) (by decide)

theorem chooseCost (i j : Fin p) : Solves Allowed (remaining i j) 2 2 := by
  have ask : Allowed (fun z => ¬live i z) := by
    simpa [vacancy,live] using Allowed.all (absent (q := 3) i 0)
  exact Solves.mux ask (pairCost j) ((pairCost i).more (by decide) (by decide))

theorem splitValue (i : Fin p) (z : Panel p 3) :
    value i z = if live i z then pair i z else 0 := by
  have r : List.finRange 3 = [0,1,2] := by decide +kernel
  rw [value.roles,r,group.cons]
  by_cases yes : live i z <;> simp only [← show live i z = available i 0 z from rfl,
    yes,pair,rest,bit] <;> simp

theorem tripleAnswer (i j h : Fin p) :
    (fun z => value i z + value j z + value h z) = menu i j h := by
  funext z
  by_cases x : live i z <;> by_cases y : live j z <;> by_cases w : live h z <;>
    simp [menu,remaining,mux,eitherRole,splitValue,x,y,w]

theorem triple (i j h : Fin p) :
    Solves (q := 3) Allowed (fun z => value i z + value j z + value h z) 5 4 := by
  rw [tripleAnswer,menu]
  have mix : Allowed (fun z => eitherRole i j z ∧ live h z) := by
    simpa [pool,vacancy,live] using Allowed.two (bothEmpty i j) (absent h 0)
  have ask : Allowed (fun z => ¬eitherRole i j z) := by
    simpa [pool] using Allowed.all (bothEmpty i j)
  have easy := ((pairCost i).plus (pairCost j)).plus (valueCost h)
  have one := chooseCost i j
  have last := Solves.mux ask (valueCost h) one
  have hard := Solves.mux mix (one.plus (pairCost h))
    (last.more (n := 3) (m := 4) (by decide) (by decide))
  exact Solves.mux (absent.both i j 0 0) easy hard

theorem total.three (fit : n+3 ≤ p)
    (first : Solves (p := p) (q := 3) Allowed (total n) t k) :
    Solves (p := p) (q := 3) Allowed (total (n+3)) (t+5) (k+4) := by
  let i : Fin p := ⟨n,by omega⟩
  let j : Fin p := ⟨n+1,by omega⟩
  let h : Fin p := ⟨n+2,fit⟩
  have eq : total (p := p) (q := 3) (n+3) =
      fun z => total n z + (value i z + value j z + value h z) := by
    funext z
    simp [total,hits,value,i,j,h,Nat.add_assoc]
  rw [eq]
  exact first.plus (triple i j h)

theorem threes (fit : n ≤ p) (room : 3*m ≤ n) :
    Solves (p := p) (q := 3) Allowed (total n) (2*n-m) (n+m) := by
  induction m generalizing n
  · exact (total.mixed (q := 3) fit (Nat.le_refl n) (by omega)).more (by omega) (by omega)
  rename_i m ih
  obtain ⟨j,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
  have earlier := ih (n := j) (by omega) (by omega)
  exact (total.three fit earlier).more (by omega) (by omega)

theorem threeRoles {A : Type} (out : Nat → A)
    (sensitive : Changes (p := p) (q := 3) (out ∘ count))
    (lo : p ≤ k) (room : 3*(k-p) ≤ p) :
    Solves (p := p) (q := 3) Allowed (out ∘ count) t k ↔ p*3 ≤ t+k := by
  constructor
  · rintro ⟨r,ok,go⟩; exact (settleBoth sensitive ok go).1
  intro time
  have reach := threes (Nat.le_refl _) room
  exact (reach.map out).more (by omega) (by omega)

end Pinwheel.Collective.Passive
