import Pinwheel.Collective.RoundsProbe

/-! On increasing inputs the unobserved prefix words still encode every past offer. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {p u w s : Nat} {x y : Row} {a a' : Offers}

open Classical

def Decodes (m q n : Nat) (ask : Poll b) :=
  ∀ a a', Domain m q n a → Domain m q n a' →
    observe q ask a = observe q ask a' → ¬ Parity m q a a'

noncomputable def age (ask : Poll b) (a : Offers) (s : Fin b) : Nat → Nat
  | 0 => 0
  | p+1 => if observe (p+1) ask a s then age ask a s p else p+1

variable {ask : Poll b} {slot : Fin b}

theorem age_le (ask : Poll b) (a : Offers) (slot : Fin b) (p : Nat) : age ask a slot p ≤ p := by
  induction p
  · exact Nat.le_refl _
  rw [age]
  split <;> omega

theorem age_at (hk : k < p) :
    observe (k+1) ask a slot ↔ age ask a slot p ≤ k := by
  induction p
  · omega
  rename_i p ih
  rw [age]
  split
  · rename_i yes
    by_cases eq : k=p
    · subst k
      exact iff_of_true yes (age_le _ _ _ _)
    exact ih (by omega)
  rename_i no
  apply iff_of_false _ (by omega)
  rintro ⟨i,hi,high⟩
  exact no ⟨i,by omega,high⟩

theorem Decodes.compare (ok : Decodes m q n ask) (first : Ordered m p n a)
    (second : Ordered m p n a') (extra : p < q)
    (same : ∀ s, age ask a s p = age ask a' s p)
    (hk : k < p) (hj : j < m) : a' k j ≤ a k j := by
  have eq : observe (k+1) ask a = observe (k+1) ask a' := by
    funext s
    rw [propext (age_at hk),propext (age_at hk),same]
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨x,ha,hb,diff⟩ := first.probe second hk extra hj lt
  exact ok _ _ ha hb (complete eq (by omega) x) diff

theorem once (tree : Solves q (Parity m q) 1 k (Domain m q n)) :
    ∃ b, b ≤ k ∧ ∃ ask : Poll b, Decodes m q n ask := by
  cases tree
  · rename_i clear
    exact ⟨0,Nat.zero_le _,fun _ _ _ => False,fun _ _ ha hb _ => clear _ _ ha hb⟩
  rename_i b ask le children
  refine ⟨_,le,ask,?_⟩
  intro a a' ha hb eq
  cases children (observe q ask a')
  rename_i clear
  exact clear _ _ ⟨ha,eq⟩ ⟨hb,rfl⟩

end Pinwheel.Collective.Rounds
