import Pinwheel.Collective.DispatchFixed

/-! Count terminal paths of a binary conversation. One simultaneous OR can be
expanded into a question and a reply with a shared positive continuation. -/
namespace Pinwheel.Collective.Dispatch



open Conversation (Tree)

variable {A B I : Type} {T : Tree A B} {u v : A} {x y : B} {b : Bool}
  {xs : List I} {a : I → A} {c : I → B} {d : Nat}

def leaf : Tree A B → B → A → Nat
  | .finish _,_,_ => 0
  | .ask f l r,x,u => if f u then l.basis.length + leaf r x u else leaf l x u
  | .reply f l r,x,u => if f x then l.basis.length + leaf r x u else leaf l x u

theorem in_range : leaf T x u < T.basis.length := by
  induction T
  · simp [leaf,Tree.basis]
  all_goals simp only [leaf,Tree.basis,List.length_append,List.length_map]
  all_goals split <;> omega

theorem mixed (e : leaf T x u = leaf T y v) : T.read x v = T.read y v := by
  induction T
  · rfl
  all_goals rename_i f l r ih jh
  all_goals have left : leaf l x u < l.basis.length := in_range
  all_goals have right : leaf l y v < l.basis.length := in_range
  all_goals simp only [leaf,Tree.read] at e ⊢
  all_goals split at e <;> split at e <;> try omega
  all_goals simp only [*,Bool.false_eq_true,if_false,if_true]
  all_goals first | exact ih (by omega) | exact jh (by omega)

theorem diagonals (nd : xs.Nodup)
    (yes : ∀ i ∈ xs, T.read (c i) (a i) = b)
    (only : ∀ i ∈ xs, ∀ j ∈ xs,
      T.read (c i) (a j) = b → T.read (c j) (a i) = b → i = j) :
    xs.length ≤ T.basis.length := by
  let z (i : I) := leaf T (c i) (a i)
  have distinct : (xs.map z).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j hi hj ne e
    exact ne (only i hi j hj ((mixed e).trans (yes j hj)) ((mixed e.symm).trans (yes i hi)))
  have sub : xs.map z ⊆ List.range T.basis.length := by
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr in_range
  simpa using distinct.length_le_of_subset sub

/-- Ask two local questions at once and branch on their OR. -/
def joint (f : A → Bool) (g : B → Bool) (l r : Tree A B) :=
  Tree.ask f (.reply g l r) r

inductive Adaptive : Nat → Tree A B → Prop
  | stop {d : Nat} (f : A → Bool) : Adaptive d (.finish f)
  | poll {d : Nat} (f : A → Bool) (g : B → Bool) {l r : Tree A B} :
    Adaptive d l → Adaptive d r → Adaptive (d+1) (joint f g l r)

theorem branches (f : A → Bool) (g : B → Bool) (l r : Tree A B) :
    (joint f g l r).read x u = if f u || g x then r.read x u else l.read x u := by
  cases z : f u <;> simp [joint,Tree.read,z]

theorem Adaptive.leaves (m : Adaptive d T) : T.basis.length ≤ 3^d := by
  induction m
  · simp [Tree.basis,Nat.one_le_pow]
  rename_i k f g l r _ _ z w
  simp only [joint,Tree.basis,List.length_append,List.length_map,Nat.pow_succ]
  omega

end Pinwheel.Collective.Dispatch
