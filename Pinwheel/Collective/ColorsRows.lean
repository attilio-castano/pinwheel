import Std

/-! A sender can test for an item outside a public set. List the sets in
an order where such a test on any row catches all rows to its right. -/
namespace Pinwheel.Collective.Colors

variable {n : Nat} {x y z : Fin n → Bool}

abbrev SetOf (n : Nat) := Fin n → Bool

def unite (x y : SetOf n) : SetOf n := fun i => x i || y i

def More (x y : SetOf n) := ∃ i, x i = false ∧ y i = true

def outside (x y : SetOf n) :=
  (List.finRange n).any fun i => !x i && y i

def put (b : Bool) (x : SetOf n) : SetOf (n+1) := Fin.cases b x

def rows : (n : Nat) → List (SetOf n)
  | 0 => [fun _ => false]
  | n+1 => (rows n).map (put false) ++ (rows n).map (put true)

theorem catches : outside x y = true ↔ More x y := by
  simp [outside, More]

theorem atRow (x : SetOf n) : outside x x = false := by
  simp [outside]

theorem atUnion (x y z : SetOf n) : outside x (unite y z) = (outside x y || outside x z) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, catches, catches, catches]
  simp [More, unite, and_or_left, exists_or]

theorem size (n : Nat) : (rows n).length = 2^n := by
  induction n
  · rfl
  simp_all [rows, Nat.pow_succ,Nat.mul_two]

theorem enumerate (x : SetOf n) : x ∈ rows n := by
  induction n
  · have eq : x = fun _ => false := funext fun i => Fin.elim0 i
    exact List.mem_singleton.mpr eq
  rename_i n ih
  let y := fun i : Fin n => x i.succ
  have eq : put (x 0) y = x := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [rows,List.mem_append]
  cases h : x 0 <;> rw [h] at eq
  · exact Or.inl (List.mem_map.mpr ⟨_,ih y,eq⟩)
  exact Or.inr (List.mem_map.mpr ⟨_,ih y,eq⟩)

theorem order (n : Nat) : (rows n).Pairwise More := by
  induction n
  · exact List.pairwise_singleton _ _
  rename_i n ih
  rw [rows,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  have left (b : Bool) : (rows n).Pairwise (fun a c => More (put b a) (put b c)) := by
    apply ih.imp
    rintro a c ⟨i,e,f⟩
    exact ⟨i.succ,e,f⟩
  refine ⟨left _,left _,?_⟩
  intro a ha b hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨0,rfl,rfl⟩

end Pinwheel.Collective.Colors
