import Pinwheel.Collective.FormulaOptions

/-! Two private inputs share a code precisely when every possible
continuation by the other participant gives the same answer. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

theorem equal {fs : List (A → Bool)} {a b : A} {g : A → Bool}
    (all : ∀ h ∈ fs, h a = h b) (ok : Span fs g) : g a = g b := by
  induction ok
  · rfl
  · exact all _ (by assumption)
  rename_i _ _ _ _ left right
  simp only [add,left,right]

theorem Exact.same (u : Exact f p v) (a b : A) :
    p.norm a = p.norm b ↔ ∀ x, f x a ↔ f x b := by
  constructor
  · intro eq x; rw [←u.reduce x a,eq,u.reduce]
  intro indist
  let l := unit A :: matrix f p
  have agree (h) (mem : h ∈ l) : h a = h b := by
    rcases List.mem_cons.mp mem with rfl|member
    · rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
    simp only [col,u.symm a x,indist x,u.symm b x]
  have one : In l (fun _ => True) := In.col (Span.row (List.mem_cons_self ..)) (by simp [unit])
  have cols y : In l (fun x => f x y) :=
    Span.enlarge (u.columns y) (List.subset_cons_of_subset _ (List.Subset.refl _))
  have eq := equal agree (u.full l one cols (p.norm b) (u.trim _))
  exact of_decide_eq_true (eq.trans (decide_eq_true rfl))

theorem Exact.classifier (u : Exact f p v) (a : A) :
    p.norm a = p.zero ↔ ∀ x, f x a ↔ v = true := by
  have h := u.same a p.zero
  rw [u.fixed _ u.mem] at h
  simpa only [u.base] using h

end Pinwheel.Collective.Formula
