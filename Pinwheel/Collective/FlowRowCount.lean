import Pinwheel.Collective.FlowConditional
import Pinwheel.Collective.CancelRanking

/-! Count discrepancies with either sign of one bit. Composition by a
permutation preserves the count. No independence premise is needed. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {i j d : Fin n} {f h : SetOf n → SetOf n} {x y : SetOf n}
  {p q r : SetOf n → Bool} {l : List (SetOf n)} {b a : Bool}

def count (p : SetOf n → Bool) := ((rows n).filter p).length

theorem distinct (n : Nat) : (rows n).Nodup := by
  apply (order n).imp
  rintro a b ⟨k,e,v⟩ rfl
  simp [e] at v

theorem shuffled (u : Function.Injective f) : ((rows n).map f).Perm (rows n) := by
  apply List.Perm.symm
  apply Cancel.permuteList
  · exact List.pairwise_map.mpr ((distinct n).imp fun e q => e (u q))
  · exact fun i _ => enumerate i
  simp

theorem onto (u : Function.Injective f) : Function.Surjective f := by
  intro v
  obtain ⟨a,_,e⟩ := List.mem_map.mp ((shuffled u).mem_iff.mpr (enumerate v))
  exact ⟨a,e⟩

theorem recount (u : Function.Injective f) : count (p ∘ f) = count p := by
  have c := ((shuffled u).filter p).length_eq
  simpa [count,List.filter_map] using c

theorem plus (e : ∀ x, (p x).toNat+(q x).toNat=(r x).toNat) : count p+count q = count r := by
  suffices k : ∀ l : List (SetOf n), (l.filter p).length+(l.filter q).length=(l.filter r).length from k _
  intro l
  induction l
  · rfl
  rename_i x l ih
  have h := e x
  cases a : p x <;> cases b : q x <;> cases c : r x <;> simp [a,b,c] at h ⊢ <;> omega

theorem covers (e : ∀ x, p x = true → q x = true ∨ r x = true) : count p ≤ count q + count r := by
  suffices k : ∀ l : List (SetOf n),
      (l.filter p).length ≤ (l.filter q).length+(l.filter r).length from k _
  intro l
  induction l
  · exact Nat.le_refl _
  rename_i x l ih
  have h := e x
  cases a : p x <;> cases b : q x <;> cases c : r x <;> simp [a,b,c] at h ⊢ <;> omega

theorem unique (e : ∀ x y, p x = true → p y = true → x = y) : count p ≤ 1 := by
  suffices k : ∀ l : List (SetOf n), l.Nodup → (l.filter p).length ≤ 1 from k _ (distinct n)
  intro l
  induction l
  · simp
  rename_i x l ih
  intro u
  obtain ⟨d,c⟩ := List.nodup_cons.mp u
  cases a : p x
  · simpa [a] using ih c
  have q : l.filter p = [] := List.filter_eq_nil_iff.mpr (fun y m v => d (e x y a v ▸ m))
  simp [a,q]

theorem some_site {cost : Nat} {test : Fin n → SetOf n → Bool}
    (e : ∀ x, p x = true → ∃ i, test i x = true) (u : ∀ i, count (test i) ≤ cost) :
    count p ≤ n*cost := by
  suffices k : ∀ g : List (Fin n), ∀ v : SetOf n → Bool,
      (∀ x, v x = true → ∃ i ∈ g, test i x = true) → count v ≤ g.length*cost by
    simpa using k (List.finRange n) p (by simpa)
  intro g
  induction g
  · intro v a
    have z : (rows n).filter v = [] := List.filter_eq_nil_iff.mpr (by simpa [enumerate] using a)
    simp [count,z]
  rename_i i is ih
  intro v a
  let rest := fun x => v x && !test i x
  have h : count v ≤ count (test i) + count rest := covers (by simp [rest]; grind)
  have l : count rest ≤ is.length*cost := ih _ (by simp [rest]; grind)
  rw [List.length_cons,Nat.succ_mul]
  have := u i
  omega

end Pinwheel.Collective.Flow.Four
