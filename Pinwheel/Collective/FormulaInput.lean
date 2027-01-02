import Pinwheel.Collective.FormulaFull

/-! Change private input representations by any surjection.
Unused bits can be discarded here, and arrays can be regrouped. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

def via (f : Query A) (e : X → A) : Query X := fun x y => f (e x) (e y)

def Index.lift (p : Index A) (e : X → A) (s : A → X) : Index X :=
  ⟨s p.zero,fun x => s (p.norm (e x)),p.reps.map s⟩

variable {fs : List (X → Bool)}

theorem Exact.rename (u : Exact f p v) (e : X → A)
    (one : In fs (fun _ => True)) (cols : ∀ y, In fs (fun x => f (e x) y))
    (a : A) (hit : a ∈ p.reps) : In fs (fun x => p.norm (e x) = a) := by
  cases v
  · have legal : a ∈ p.live (!false) := hit
    apply (u.negate.select e (mask := fun _ => True) _ legal).iff
    · simp
    intro y
    exact (In.toggle one (cols y)).iff (by simp [neg])
  apply (u.select e (mask := fun _ => True) _ (z := a) hit).iff
  · simp
  exact fun y => (cols y).iff (by simp)

theorem Exact.lift (u : Exact f p v) (e : X → A) (s : A → X) (onto : ∀ y, e (s y) = y) :
    Exact (via f e) (p.lift e s) v := by
  have inj {x y} (eq : s x = s y) : x = y := by simpa only [onto] using congrArg e eq
  refine ⟨fun x y => u.symm _ _,?_,?_,image u.uniq (fun _ _ _ _ => inj),
    List.mem_map_of_mem u.mem,fun _ => List.mem_map_of_mem (u.trim _),?_,?_⟩
  · simp [via,Index.lift,onto,u.base]
  · simp [via,Index.lift,onto,u.reduce]
  · intro x mem
    obtain ⟨a,yes,rfl⟩ := List.mem_map.mp mem
    simp only [Index.lift,onto,u.fixed _ yes]
  intro l one cols x mem
  obtain ⟨a,yes,rfl⟩ := List.mem_map.mp mem
  have full (y : A) : In l (fun t => f (e t) y) := by simpa only [via,onto] using cols (s y)
  apply (u.rename e one full _ yes).iff
  intro t
  exact ⟨congrArg s,inj⟩

end Pinwheel.Collective.Formula
