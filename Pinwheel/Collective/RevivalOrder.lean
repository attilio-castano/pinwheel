import Pinwheel.Collective.RevivalLower

/-! Order the distinct changed targets. When a target itself moves, schedule its destination next if still available. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}

def Ordered (f : ι → ι) : List ι → Prop
  | [] => True
  | y::ys => f y ∉ ys.tail ∧ Ordered f ys

structure Plan (f : ι → ι) (a : Option ι) (xs ys : List ι) : Prop where
  unique : ys.Nodup
  same : ∀ z, z ∈ ys ↔ z ∈ xs
  first : ∀ z, a = some z → z ∉ ys.tail
  ok : Ordered f ys

variable [DecidableEq ι] {a : Option ι} {n : Nat}

def choose (a : Option ι) (x : ι) (xs : List ι) :=
  match a with
  | none => x
  | some y => if y ∈ x::xs then y else x

def remove (y : ι) (xs : List ι) := xs.filter (fun z => decide (z ≠ y))

def walk (f : ι → ι) : Nat → Option ι → List ι → List ι
  | 0, _, _ => []
  | _+1, _, [] => []
  | k+1, a, x::xs =>
    let y := choose a x xs
    y :: walk f k (some (f y)) (remove y (x::xs))

theorem inside (a : Option ι) (x : ι) (xs : List ι) : choose a x xs ∈ x::xs := by
  cases a <;> simp [choose]
  split <;> simp_all

theorem progress (h : y ∈ xs) : (remove y xs).length < xs.length := by
  unfold remove
  induction xs
  · simp at h
  rename_i x xs ih
  by_cases eq : x = y
  · simpa [eq] using Nat.lt_succ_of_le
      (List.length_filter_le (fun z => decide (z ≠ y)) xs)
  · have p := ih (by simpa [Ne.symm eq] using h)
    simpa [eq] using Nat.succ_lt_succ p

theorem cons (pick : choose a x xs = y)
    (tail : Plan f (some (f y)) (remove y (x::xs)) ys) :
    Plan f a (x::xs) (y::ys) := by
  subst y
  constructor
  · simp [tail.same,remove,tail.unique]
  · intro z
    have := inside a x xs
    rw [List.mem_cons,tail.same]
    simp [remove]
    grind
  · rintro z rfl
    rw [List.tail_cons,tail.same]
    simp [remove,choose]
    grind
  · exact ⟨tail.first _ rfl,tail.ok⟩

theorem ordered (f : ι → ι) (a : Option ι) (fuel : xs.length ≤ n) :
    Plan f a xs (walk f n a xs) := by
  induction n generalizing a xs
  · simp only [Nat.le_zero,List.length_eq_zero_iff] at fuel
    subst xs
    exact ⟨List.nodup_nil,fun _ => Iff.rfl,fun _ _ => List.not_mem_nil,True.intro⟩
  rename_i n ih
  cases xs
  · exact ⟨List.nodup_nil,fun _ => Iff.rfl,fun _ _ => List.not_mem_nil,True.intro⟩
  rename_i x xs
  apply cons rfl
  exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (progress (inside a x xs)) fuel))

def destinations (g : List ι) (f : ι → ι) :=
  let xs := (g.filter (fun x => decide (f x ≠ x))).map f
  walk f xs.length none xs

theorem order (g : List ι) (f : ι → ι) :
    Targets g f (destinations g f) ∧ Ordered f (destinations g f) := by
  let xs := (g.filter (fun x => decide (f x ≠ x))).map f
  have a := ordered f none (Nat.le_refl xs.length)
  refine ⟨⟨a.unique,?_⟩,a.ok⟩
  intro y
  exact (a.same y).trans (by simp [xs,and_assoc])

end Pinwheel.Collective.Revival
