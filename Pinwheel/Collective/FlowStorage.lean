import Pinwheel.Collective.FlowRetain
import Pinwheel.Collective.QueryCount

/-! Count closed memory classes by the presence of a speaker.
Each class has just one normal form. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex
open Query (Count)

variable {ι : Type} {p q : ι → Prop} {n m : Nat}

theorem rows (c : Count p m) (n : Nat) :
    Count (fun x : Fin n → ι => ∀ i, p (x i)) (m^n) := by
  obtain ⟨l,u,rfl,h⟩ := c
  apply Query.enumerate ((Pairs.fins l.length).arrows n) _ (fun y i => l.get (y i))
  · intro a b e
    exact funext fun i => Fin.ext ((List.getElem_inj u).mp (congrFun e i))
  intro x
  constructor
  · intro z
    obtain ⟨y,e⟩ := Classical.axiomOfChoice fun i => List.mem_iff_get.mp ((h _).mpr (z i))
    exact ⟨y,funext e⟩
  rintro ⟨y,rfl⟩ i
  exact (h _).mp (List.get_mem _ _)

theorem remove (a : Count p m) (b : Count q n) (s : ∀ i, q i → p i) :
    Count (fun i => p i ∧ ¬q i) (m-n) := by
  classical
  obtain ⟨l,u,rfl,h⟩ := a
  let r := l.filter (fun i => decide (¬q i))
  have c : Count (fun i => p i ∧ ¬q i) r.length :=
    ⟨r,u.filter _,rfl,by simp [r,h]⟩
  obtain ⟨t,v,e,k⟩ := Query.disjoint c b (fun _ z w => z.2 w)
  have d : t.length = l.length := Nat.le_antisymm
    (v.length_le_of_subset (by intro i a; rw [k] at a; rw [h]; grind))
    (u.length_le_of_subset (by intro i a; rw [h] at a; rw [k]; grind))
  rwa [show l.length-n = r.length by omega]

def fourLetters (s : Phase) := s ≠ .b7
def threeLetters (s : Phase) := fourLetters s ∧ s ≠ .live
def twoLetters (s : Phase) := s = .a5 ∨ s = .b6

def normal (z : States (Fin n)) := saved (List.finRange n) z = z

def volume (n : Nat) := 4^n - 3^n + 2^n

def letters (n : Nat) (p : Phase → Prop) (z : States (Fin n)) := ∀ i, p (z i)

theorem all4 : Count fourLetters 4 := by
  refine ⟨[.live,.a4,.a5,.b6],by decide +kernel,rfl,?_⟩
  intro x; cases x <;> simp [fourLetters]

theorem all3 : Count threeLetters 3 := by
  refine ⟨[.a4,.a5,.b6],by decide +kernel,rfl,?_⟩
  intro x; cases x <;> simp [threeLetters,fourLetters]

theorem all2 : Count twoLetters 2 := by
  refine ⟨[.a5,.b6],by decide +kernel,rfl,?_⟩
  intro x; simp [twoLetters]

theorem norm (z : States (Fin n)) :
    normal z ↔ (letters n fourLetters z ∧ ¬letters n threeLetters z) ∨ letters n twoLetters z := by
  have h : audible (List.finRange n) z = true ↔ ∃ i, z i = .live := by
    simp [audible,off]
  have pos (s : Phase) : compacted true s = s ↔ fourLetters s := by
    cases s <;> simp [compacted,reduce,fourLetters]
  simp only [normal,saved,funext_iff,Function.comp_apply]
  by_cases b : audible (List.finRange n) z = true
  · rw [b]
    simp only [pos,letters]
    obtain ⟨i,e⟩ := h.mp b
    grind [twoLetters,threeLetters,fourLetters]
  have u (i : Fin n) : z i ≠ .live := fun e => b (h.mpr ⟨i,e⟩)
  simp only [Bool.eq_false_iff.mpr b,letters]
  have neg (i : Fin n) : compacted false (z i) = z i ↔ twoLetters (z i) := by
    have k := u i
    cases e : z i <;> simp [e] at k <;> simp [compacted,reduce,twoLetters]
  simp only [neg]
  grind [threeLetters]

theorem exact (n : Nat) : Count (normal (n:=n)) (volume n) := by
  have a := remove (rows all4 n) (rows all3 n) (fun _ h i => (h i).1)
  have e : normal (n:=n) = fun z =>
      (letters n fourLetters z ∧ ¬letters n threeLetters z) ∨ letters n twoLetters z :=
    funext fun z => propext (norm z)
  rw [e]
  apply Query.disjoint a (rows all2 n)
  intro z h q
  apply h.2
  intro i
  have p := q i
  grind [twoLetters,threeLetters]

theorem canonical (z : States (Fin n)) :
    ∃ y, (normal y ∧ Equivalent (List.finRange n) z y) ∧
      ∀ r, normal r ∧ Equivalent (List.finRange n) z r → r = y := by
  refine ⟨saved (List.finRange n) z,⟨kept,quotient.mpr kept.symm⟩,?_⟩
  rintro y ⟨u,k⟩
  exact (Eq.symm u).trans (quotient.mp k).symm

end Pinwheel.Collective.Flow.Capture
