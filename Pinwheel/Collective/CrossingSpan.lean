import Pinwheel.Collective.Conversation

/-! Extract the conjunction of a chosen set of edges by varying the other
participant's mask. The underlying column space uses XOR over Bool. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X I J : Type} {fs : List (X → Bool)}

def In (fs : List (X → Bool)) (p : X → Prop) :=
  Span fs (fun x => decide (p x))

variable {a b k : X → Prop}

theorem In.iff (f : In fs a) (eq : ∀ x, a x ↔ b x) : In fs b := by
  rwa [show b = a from funext fun x => propext (eq x).symm]

theorem In.col {c : X → Bool} (f : Span fs c) (eq : ∀ x, c x = true ↔ a x) :
    In fs a := by
  have same : c = fun x => decide (a x) := by
    funext x; rw [Bool.eq_iff_iff, decide_eq_true_eq, eq]
  rwa [same] at f

theorem In.conjoin (u : In fs a) (v : In fs b) (both : In fs fun x => a x ∨ b x) :
    In fs fun x => a x ∧ b x := by
  apply In.col (Span.sum u (Span.sum v both))
  intro x; by_cases p : a x <;> by_cases q : b x <;> simp [add,p,q]

theorem In.toggle (o : In fs (fun _ => True)) (u : In fs a) :
    In fs fun x => ¬a x := by
  apply In.col (Span.sum o u)
  intro x; simp [add]

theorem In.pick (p : I → X → Prop) (u : List I) (ne : u ≠ [])
    (each : ∀ s : I → Prop, (∀ i, s i → i ∈ u) →
      In fs fun x => k x ∧ ∃ i, s i ∧ p i x) :
    In fs fun x => k x ∧ ∀ i ∈ u, p i x := by
  induction u generalizing k
  · contradiction
  rename_i i u ih
  have first : In fs fun x => k x ∧ p i x :=
    (each (fun j => j = i) (by simp)).iff (by simp)
  by_cases done : u = []
  · subst u; exact first.iff (by simp)
  apply In.iff (ih (k := fun x => k x ∧ p i x) done ?_) (by simp [and_assoc])
  intro s sub
  have other := each s (fun j h => List.mem_cons_of_mem _ (sub j h))
  have joined := each (fun j => j = i ∨ s j) (by
    intro j yes; rcases yes with rfl|h; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (sub _ h))
  apply In.iff (first.conjoin other (joined.iff ?_))
  · intro x; simp [and_assoc]; grind
  intro x; simp [or_and_right, exists_or, and_or_left]

theorem In.rows (p : I → J → X → Prop) (u : List I) (v : I → List J)
    (nodup : u.Nodup) (ne : ∀ i ∈ u, v i ≠ [])
    (each : ∀ s : I → J → Prop,
      In fs fun x => k x ∧ ∀ i ∈ u, ∃ j, s i j ∧ p i j x) :
    In fs fun x => k x ∧ ∀ i ∈ u, ∀ j ∈ v i, p i j x := by
  induction u generalizing k
  · exact (each (fun _ _ => False)).iff (by simp)
  rename_i i u ih
  obtain ⟨out,unique⟩ := List.nodup_cons.mp nodup
  have valid : ∀ i ∈ u, v i ≠ [] := fun _ mem => ne _ (List.mem_cons_of_mem _ mem)
  apply In.iff (ih (k := fun x => k x ∧ ∀ j ∈ v i, p i j x) unique valid ?_) (by simp [and_assoc])
  intro s
  let base := fun x => k x ∧ ∀ a ∈ u, ∃ j, s a j ∧ p a j x
  apply In.iff (In.pick (k := base) (p i) (v i) (ne i (List.mem_cons_self ..)) ?_)
    (fun x => by simp [base,and_assoc,and_left_comm,and_comm])
  intro r _; apply (each (fun a => if a = i then r else s a)).iff
  intro x; simp only [base, List.forall_mem_cons, if_true]
  have diff (a) (mem : a ∈ u) : a ≠ i := by rintro rfl; contradiction
  simp +contextual [diff, and_left_comm, and_comm]

variable {m n : Nat}

theorem In.collect (p : Fin n → Fin m → X → Prop) (r : Fin n → Fin m → Prop)
    (ne : ∃ i j, r i j)
    (each : ∀ s : Fin n → Fin m → Prop,
      In fs fun x => ∃ i j, s i j ∧ p i j x) :
    In fs fun x => ∀ i j, r i j → p i j x := by
  let all := (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i,j)
  let u := all.filter (fun z => decide (r z.1 z.2))
  have mem (i j) : (i,j) ∈ u ↔ r i j := by simp [u,all]
  obtain ⟨i,j,edge⟩ := ne
  refine In.iff (In.pick (k := fun _ => True) (fun z : Fin n × Fin m => p z.1 z.2) u
    (List.ne_nil_of_mem ((mem i j).mpr edge)) ?_) ?_
  · intro s _; apply (each (fun a b => s (a,b))).iff; simp [Prod.exists]
  intro x; simp [Prod.forall,mem]

theorem In.gather (p : Fin n → Fin m → X → Prop) (r : Fin n → Fin m → Prop)
    (each : ∀ s : Fin n → Fin m → Prop,
      In fs fun x => k x ∧ ∀ i, (∃ j, r i j) → ∃ j, s i j ∧ p i j x) :
    In fs fun x => k x ∧ ∀ i j, r i j → p i j x := by
  let u := (List.finRange n).filter fun i => decide (∃ j, r i j)
  let v := fun i => (List.finRange m).filter fun j => decide (r i j)
  have ne : ∀ i ∈ u, v i ≠ [] := by
    intro i mem; simp [u] at mem; obtain ⟨j,h⟩ := mem; exact List.ne_nil_of_mem (a := j) (by simp [v,h])
  refine In.iff (In.rows (k := k) p u v (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange _)) ne ?_) ?_
  · intro s; exact (each s).iff (by simp [u])
  intro x; simp [u,v]; grind

end Pinwheel.Collective.Crossing
