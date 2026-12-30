import Pinwheel.Collective.FormulaProduct

/-! Lift each selector to one coordinate of a product. Restore
an omitted zero class by complementing the sum of the others. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

variable {fs : List (X → Bool)}

theorem sumOfClasses (a : X → A) (l : List A) (uniq : l.Nodup)
    (all : ∀ y ∈ l, In fs (fun x => a x = y)) : In fs fun x => a x ∈ l := by
  induction l
  · exact In.col Span.zero (by simp)
  rename_i y l ih
  obtain ⟨no,ok⟩ := List.nodup_cons.mp uniq
  have rest := ih ok (fun _ h => all _ (List.mem_cons_of_mem _ h))
  apply In.col (Span.sum (all _ (List.mem_cons_self ..)) rest)
  intro x
  by_cases eq : a x = y
  · simp [add,eq,no]
  simp [add,eq]

theorem pair.delta (u : Exact f p v) (z : Exact g q w) {l : List (A × B → Bool)}
    (cols : ∀ y, In l (fun x => both f g x y)) (t : A × B) (mem : t ∈ block p q v w) :
    In l (fun x => (pair p q v w).norm x = t) := by
  obtain ⟨a,b⟩ := grid.mem.mp mem
  apply In.iff (z.select (X := A × B) Prod.snd (mask := fun x => p.norm x.1 = t.1) _ b)
  · exact fun x => (pair.atLive u z t mem x).symm
  intro y
  apply In.iff (u.select (X := A × B) Prod.fst (mask := fun x => g x.2 y) _ a)
  · exact fun _ => and_comm
  intro x
  exact (cols (x,y)).iff (fun _ => and_comm)

theorem pair.full (u : Exact f p v) (z : Exact g q w) : Full (both f g) (pair p q v w) := by
  intro l one cols a mem
  have active := pair.delta u z cols
  by_cases yes : a ∈ block p q v w
  · exact active _ yes
  have rest := sumOfClasses _ _ (block.unique u z) active
  apply (In.toggle one rest).iff
  intro x
  have inside := pair.trim u z x
  simp only [pair] at mem
  split at mem
  · contradiction
  rename_i no
  have eq := (List.mem_cons.mp mem).resolve_right yes
  constructor
  · intro lost
    rw [eq]
    suffices (pair p q v w).norm x ∈ (p.zero,q.zero) :: block p q v w from
    (List.mem_cons.mp this).resolve_right lost
    simpa only [pair,if_neg no] using inside
  intro same
  rw [same]
  exact yes

theorem Exact.product (u : Exact f p v) (z : Exact g q w) :
    Exact (both f g) (pair p q v w) (v && w) := by
  refine ⟨?_,?_,pair.reduce u z,pair.unique u z,pair.zero u z,pair.trim u z,
    pair.fixed u z,pair.full u z⟩
  · exact fun _ _ => and_congr (u.symm _ _) (z.symm _ _)
  intro x
  simp [both,pair,u.base,z.base]

end Pinwheel.Collective.Formula
