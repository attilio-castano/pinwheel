import Pinwheel.Collective.FormulaIndex

/-! Eliminate the extra column at the zero row. The remaining
selectors can be used inside any subproblem under an arbitrary mask. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

noncomputable def col (f : Query A) (y : A) := fun x => decide (f x y)
noncomputable def matrix (f : Query A) (p : Index A) := p.reps.map (col f)

def unit (A : Type) := fun _ : A => true

variable {z : A} {fs : List (X → Bool)} {mask : X → Prop}

theorem Exact.columns (u : Exact f p v) (y : A) : In (matrix f p) (fun x => f x y) := by
  apply In.col (Span.row (List.mem_map.mpr ⟨p.norm y,u.trim _,rfl⟩))
  intro x
  simp [col,u.reduce]

theorem Exact.clean (u : Exact f p false) :
    (matrix f p).map (Span.clear p.zero (unit A)) = matrix f p := by
  unfold matrix
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  funext y
  have z : ¬ f p.zero x := fun yes => Bool.false_ne_true ((u.base _).mp ((u.symm _ _).mp yes))
  simp [Function.comp,Span.clear,unit,col,z]

theorem Exact.selectZero (u : Exact f p false) (mem : z ∈ p.live false) :
    In (matrix f p) (fun x => p.norm x = z) := by
  have one : In (unit A :: matrix f p) (fun _ => True) :=
    In.col (Span.row (List.mem_cons_self ..)) (by simp [unit])
  obtain ⟨yes,ne⟩ := (u.alive _).mp mem
  have extra := u.full _ one
    (fun y => Span.enlarge (u.columns y) (List.subset_cons_of_subset _ (List.Subset.refl _))) z yes
  have off : p.norm p.zero ≠ z := by rw [u.fixed _ u.mem]; grind
  have out := Span.prune (fs := []) (gs := matrix f p) (g := unit A) (a := p.zero)
    extra rfl (decide_eq_false off)
  rw [List.nil_append,u.clean] at out
  exact out

theorem Exact.extract (u : Exact f p v) (mem : z ∈ p.live v) :
    In (matrix f p) (fun x => p.norm x = z) := by
  cases v
  · exact u.selectZero mem
  have one := (u.columns p.zero).iff (b := fun _ => True) (by simp [u.base])
  exact u.full _ one u.columns _ ((u.alive _).mp mem).1

theorem Exact.select (u : Exact f p v) (a : X → A)
    (cols : ∀ y, In fs (fun x => mask x ∧ f (a x) y)) (mem : z ∈ p.live v) :
    In fs (fun x => mask x ∧ p.norm (a x) = z) := by
  let T (g : A → Bool) (x : X) := decide (mask x) && g (a x)
  apply In.col (c := T (fun x => decide (p.norm x = z)))
  · apply (u.extract mem).morph (T := T)
    · funext x; simp [T]
    · intro g h; funext x; simp [T,add,Bool.and_xor_distrib_left]
    intro c hit
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hit
    simpa [T,col,In] using cols y
  intro x
  simp [T]

end Pinwheel.Collective.Formula
