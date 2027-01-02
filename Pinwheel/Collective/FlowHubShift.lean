import Pinwheel.Collective.FlowHub

/-! Three changes to the remaining subproblem. Move a leaf to the
center, put the center where it belongs, or coalesce there. -/
namespace Pinwheel.Collective.Flow.Hub

open InPlace

variable {α : Type} [DecidableEq α] {z a b x : α} {l : List α}
  {f : α → α} {vacant : Bool} {fuel : Nat}

structure Refines (z : α) (vacant : Bool) (f : α → α) (l : List α)
    (p : Successor α) : Prop where
  invariant : Good z vacant p.state.target p.state.left
  decrease : supply z vacant p.state.target p.state.left < supply z vacant f l
  transfer : ∀ x, (vacant = true → f x ≠ z) → p.state.target (p.op.foldl (act z) x) = f x

theorem skip (h : Good z vacant f (a::l)) (e : f a = a ∨ (vacant = true ∧ f a = z)) :
    Refines z vacant f (a::l) ⟨[],f,l⟩ := by
  refine ⟨⟨fun v => h.distinct (List.mem_cons_of_mem _ v),h.injective,?_⟩,?_,fun _ _ => rfl⟩
  · intro i u w
    by_cases p : i = a
    · subst i; exact e
    exact h.outside i u (by simp [p,w])
  simp [supply]

theorem resume (h : Good z vacant f (a::l)) (k : f z = z) :
    Refines z vacant f (a::l) ⟨[⟨a,false⟩],f ∘ swap z a,if vacant then l else a::l⟩ := by
  obtain ⟨p,t⟩ : z ≠ a ∧ z ∉ l := by simpa only [List.mem_cons,not_or] using h.distinct
  refine ⟨⟨?_,transport h,?_⟩,?_,?_⟩
  · cases vacant <;> simp [p,t]
  · intro i u w
    dsimp at w ⊢
    by_cases m : i = a
    · subst i
      simp [swap,u,k]
      grind
    rw [show swap z a i = i by simp [swap,u,m]]
    exact h.outside _ u (by grind)
  · have j : vacant = false → f a ≠ z := by
      intro e l
      exact p (h.injective e (k.trans l.symm))
    cases e : vacant <;> simp [supply,swap,k] <;> grind
  intro v _
  exact congrArg f (inverse z a v)

theorem place (h : Good z vacant f l) (k : f z ≠ z) (w : f z ∈ l) :
    Refines z vacant f l ⟨[⟨f z,false⟩],f ∘ swap z (f z),l.erase (f z)⟩ := by
  refine ⟨⟨fun u => h.distinct (List.mem_of_mem_erase u),transport h,?_⟩,?_,fun v _ => congrArg f (inverse z (f z) v)⟩
  · intro i u r
    by_cases m : i = f z
    · subst i
      simp [swap,k]
    simp only [Function.comp_apply,show swap z (f z) i = i by simp [swap,u,m]]
    exact h.outside _ u (fun q => r ((List.mem_erase_of_ne m).mpr q))
  have pn : 0 < l.length := List.length_pos_of_mem w
  simp only [supply,List.length_erase_of_mem w]
  grind

theorem merge (h : Good z vacant f l) (k : f z ≠ z) (w : f z ∉ l) :
    Refines z vacant f l ⟨[⟨f z,true⟩],fixBoth z f,l⟩ := by
  have q := h.outside _ k w
  have v : vacant = true := by
    cases e : vacant
    · exact False.elim (k (h.injective e (by grind)))
    rfl
  refine ⟨⟨h.distinct,by simp [v],?_⟩,?_,?_⟩
  · intro i u r
    by_cases m : i = f z
    · left; simp [fixBoth,m]
    simpa [fixBoth,u,m] using h.outside i u r
  · simp [supply,fixBoth,v,k]
  intro i t
  have p := t v
  simp [act,edit,fixBoth]
  grind

theorem progress {p : Successor α} (h : Good z vacant f l) (q : next z vacant f l = some p) :
    Refines z vacant f l p := by
  unfold next at q
  split at q
  · cases l <;> simp at q
    split at q <;> simp at q <;> subst p
    · exact skip h ‹_›
    exact resume h ‹_›
  split at q <;> simp at q <;> subst p
  · exact place h ‹_› ‹_›
  exact merge h ‹_› ‹_›

theorem idle (h : Good z vacant f l) (q : next z vacant f l = none)
    (t : vacant = true → f x ≠ z) : x = f x := by
  unfold next at q
  split at q
  · rename_i e
    cases l
    · by_cases i : x = z
      · exact i ▸ e.symm
      have k := h.outside x i (by simp)
      grind
    simp at q
    split at q <;> contradiction
  split at q <;> contradiction

theorem enough (h : Good z vacant f l) (c : supply z vacant f l ≤ fuel)
    (t : vacant = true → f x ≠ z) : (trace z vacant fuel f l).foldl (act z) x = f x := by
  induction fuel generalizing x f l
  · cases e : next z vacant f l with
    | none => exact idle h e t
    | some p => have r := (progress h e).decrease; omega
  rename_i n ih
  rw [trace]
  cases e : next z vacant f l
  · exact idle h e t
  rename_i p
  have o := progress h e
  have r := o.decrease
  have a := o.transfer x t
  simp only [List.foldl_append]
  exact (ih o.invariant (by omega) (by rwa [a])).trans a

end Pinwheel.Collective.Flow.Hub
