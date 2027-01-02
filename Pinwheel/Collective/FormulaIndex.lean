import Pinwheel.Collective.CrossingLocal

/-! Index the private rows of a two-party problem. The constant row
at the distinguished point will govern both negation and product. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}

abbrev Query (A : Type) := A → A → Prop

structure Index (A : Type) where
  zero : A
  norm : A → A
  reps : List A

/-- With the all-ones column, all row-class indicators are in the span. -/
def Full (f : Query A) (p : Index A) :=
  ∀ fs, In fs (fun _ => True) → (∀ y, In fs (fun x => f x y)) →
    ∀ a ∈ p.reps, In fs (fun x => p.norm x = a)

structure Exact (f : Query A) (p : Index A) (v : Bool) : Prop where
  symm : ∀ x y, f x y ↔ f y x
  base : ∀ x, f x p.zero ↔ v = true
  reduce : ∀ x y, f x (p.norm y) ↔ f x y
  uniq : p.reps.Nodup
  mem : p.zero ∈ p.reps
  trim : ∀ x, p.norm x ∈ p.reps
  fixed : ∀ x ∈ p.reps, p.norm x = x
  full : Full f p

variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

noncomputable def Index.live (p : Index A) (v : Bool) :=
  if v then p.reps else p.reps.erase p.zero

def neg (f : Query A) : Query A := fun x y => ¬ f x y

theorem Exact.negate (u : Exact f p v) : Exact (neg f) p (!v) := by
  refine ⟨fun x y => not_congr (u.symm _ _),?_,fun x y => not_congr (u.reduce _ _),
    u.uniq,u.mem,u.trim,u.fixed,?_⟩
  · intro x; simp [neg,u.base]
  intro fs one cols
  apply u.full fs one
  intro y
  exact (In.toggle one (cols y)).iff (by simp [neg])

theorem Exact.nodup (u : Exact f p v) : (p.live v).Nodup := by
  cases v <;> simp [Index.live,u.uniq,u.uniq.erase]

theorem Exact.alive (u : Exact f p v) (x : A) :
    x ∈ p.live v ↔ x ∈ p.reps ∧ (v = true ∨ x ≠ p.zero) := by
  cases v <;> simp [Index.live,u.uniq.mem_erase_iff,and_comm]

theorem Exact.active (u : Exact f p v) (x : A) (mem : x ∈ p.live v) : p.norm x = x := by
  exact u.fixed x ((u.alive x).mp mem).1

theorem Exact.zero (u : Exact f p v) : p.zero ∈ p.live v ↔ v = true := by
  simp [u.alive,u.mem]

theorem Exact.drop (u : Exact f p v) (x : A) (lost : p.norm x ∉ p.live v) :
    v = false ∧ p.norm x = p.zero := by
  simpa [u.alive,u.trim] using lost

theorem Exact.size (u : Exact f p v) : (p.live v).length + (!v).toNat = p.reps.length := by
  cases v
  · have pos := List.length_pos_of_mem u.mem
    simp [Index.live,List.length_erase_of_mem u.mem]; omega
  simp [Index.live]

end Pinwheel.Collective.Formula
