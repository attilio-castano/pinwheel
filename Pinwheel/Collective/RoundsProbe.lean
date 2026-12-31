import Pinwheel.Collective.RoundsPath

/-! A final participant can test any coordinate of a partial maximum even through the parity output. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {p u w s : Nat} {x y : Row} {a a' : Offers}

def guard (n j v : Nat) : Row := set (fun _ => n-1) j v

def finish (k : Nat) (a : Offers) (x : Row) : Offers := fun i => if i < k then a i else x

def Ordered (m p n : Nat) (a : Offers) :=
  ∀ j, j < m → Rising p n (fun i => a i j)

variable {ask : Poll b}

theorem Ordered.finished (sorted : Ordered m p n a) (hk : k < p)
    (size : v < n) : Domain m q n (finish (k+1) a (guard n j v)) := by
  intro i _ l hl
  unfold finish
  split
  · exact (sorted l hl).small _ (by omega)
  unfold guard set
  split <;> (try dsimp) <;> omega

theorem Ordered.final (sorted : Ordered m p n a) (hk : k < p) (extra : p < q)
    (hj : j < m) (v : Nat) :
    Top m q (finish (k+1) a (guard n j v)) (guard n j (max (a k j) v)) := by
  constructor
  · intro i hi l hl
    by_cases eq : l=j
    · subst l
      unfold finish guard set
      split
      · have le : a i j ≤ a k j := (sorted j hj).up i k (by omega) hk
        simp
        omega
      simp
      omega
    unfold finish
    split
    · have lo : a i l < n := (sorted l hl).small i (by omega)
      simp [guard,set,eq]
      omega
    simp [guard,set,eq]
  intro l hl _
  by_cases eq : l=j
  · subst l
    by_cases le : a k j ≤ v
    · exact ⟨k+1,by omega,by simp [finish,guard,set,Nat.max_eq_right le]⟩
    exact ⟨k,by omega,by simp [finish,guard,set,Nat.max_eq_left (show v ≤ a k j by omega)]⟩
  exact ⟨k+1,by omega,by simp [finish,guard,set,eq]⟩

theorem complete (eq : observe k ask a = observe k ask a') (le : k ≤ q) (x : Row) :
    observe q ask (finish k a x) = observe q ask (finish k a' x) := by
  have rule (d : Offers) (s : Fin b) : observe q ask (finish k d x) s ↔
      observe k ask d s ∨ ∃ i, k ≤ i ∧ i < q ∧ ask s i x := by
    constructor
    · rintro ⟨i,hi,yes⟩
      unfold finish at yes
      split at yes
      · exact Or.inl ⟨i,‹_›,yes⟩
      exact Or.inr ⟨i,by omega,hi,yes⟩
    rintro (⟨i,hi,yes⟩ | ⟨i,lo,hi,yes⟩)
    · exact ⟨i,by omega,by simpa [finish,hi] using yes⟩
    exact ⟨i,hi,by simpa [finish,Nat.not_lt.mpr lo] using yes⟩
  funext s
  rw [propext (rule a s),propext (rule a' s),eq]

theorem Ordered.probe (first : Ordered m p n a) (second : Ordered m p n a')
    (hk : k < p) (extra : p < q) (hj : j < m) (lt : a k j < a' k j) :
    ∃ x, Domain m q n (finish (k+1) a x) ∧ Domain m q n (finish (k+1) a' x) ∧
      Parity m q (finish (k+1) a x) (finish (k+1) a' x) := by
  let v := a' k j - 1
  have big : a' k j < n := (second j hj).small k hk
  have upper : v < n := by omega
  refine ⟨guard n j v,first.finished hk upper,second.finished hk upper,_,_,
    first.final hk extra hj v,second.final hk extra hj v,?_⟩
  unfold guard
  have left := mass_set (fun _ => n-1) hj (max (a k j) v)
  have right := mass_set (fun _ => n-1) hj (max (a' k j) v)
  omega

end Pinwheel.Collective.Rounds
