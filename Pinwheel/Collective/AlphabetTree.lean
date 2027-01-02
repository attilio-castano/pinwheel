import Pinwheel.Collective.AlphabetPayload

/-! Extract an ordered tree from an arbitrary mask election with fixed loss dates. -/
namespace Pinwheel.Collective.Alphabet

variable {i j l m u w x y p q v : Nat} {r : Nat → Nat}
  {t : Mask} {xs : List Mask}

/-- A full ordered tree on the nonempty half-open interval [l,u).
The depth of each leaf plus its data width must fit the height budget. -/
inductive Tree (r : Nat → Nat) : Nat → Nat → Nat → Prop
  | leaf {i w : Nat} (bound : r i ≤ w) : Tree r i (i+1) w
  | fork {l m u w : Nat} (lo : l < m) (hi : m < u)
      (left : Tree r l m w) (right : Tree r m u w) : Tree r l u (w+1)

def Carries (xs : List Mask) (r : Nat → Nat) (l u : Nat) :=
  ∀ i, Member l u i → Separates xs i (r i)

theorem extract (budget : Nat) (h : Stable xs l u) (lt : l < u)
    (room : ∀ i, Member l u i → r i ≤ free xs i + budget) :
    Tree r l u (xs.length + budget) := by
  induction xs generalizing l u budget
  · have one : u = l+1 := by
      by_cases b : l+1 < u
      · exact False.elim (h.order l (l+1) (by omega) (by omega) b)
      · omega
    subst u
    apply Tree.leaf
    exact room l ⟨by omega,lt⟩
  rename_i t xs ih
  by_cases d : Decides t l u
  · obtain ⟨m,a,b,left,right⟩ := h.split d
    have remain : ∀ i, Member l u i → r i ≤ free xs i + budget := by
      intro i hi
      simpa only [free_drop xs (h.rigid d hi)] using room i hi
    rw [List.length_cons,Nat.succ_add]
    refine .fork a b (ih budget left a ?_) (ih budget right b ?_)
    · exact fun i hi => remain i ⟨hi.1,Nat.lt_trans hi.2 b⟩
    · exact fun i hi => remain i ⟨Nat.le_trans (Nat.le_of_lt a) hi.1,hi.2⟩
  · rw [List.length_cons,Nat.succ_add,← Nat.add_succ]
    apply ih (budget+1) (h.tail (Nat.le_refl _) (Nat.le_refl _) d) lt
    intro i hi
    have e := free_cons t xs i
    specialize room i hi
    omega

theorem lower (h : Stable xs l u) (s : Carries xs r l u) (lt : l < u) :
    Tree r l u xs.length := by
  exact extract 0 h lt fun i hi => allowance (s i hi)

end Pinwheel.Collective.Alphabet
