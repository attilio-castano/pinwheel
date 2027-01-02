import Pinwheel.Collective.StarsFraction

/-! Count a property on a single layer, and on copies distinguished by the choice
of one extra letter. Raise moves from rank k to any strictly larger signature. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}
  {x y z : Name} {l : Family} {p q : Name → Bool}

def Raise (p q : Name → Bool) := ∀ x y, p x = true → below x y → rank x < rank y → q y = true

def mass (w : List Nat) (k : Int) (p : Name → Bool) := ((layer w k).filter p).length

def colored (u : Nat) (w : List Nat) (k : Int) (p : Name → Bool) :=
  ((colors (layer w k) u).filter p).length

def atLetter (a : Nat) (p : Name → Bool) := fun x => p (a::x)

theorem refl (x : Name) : below x x := by
  induction x <;> simp [below, *]

theorem Raise.fixed (h : Raise p q) (a : Nat) : Raise (atLetter a p) (atLetter a q) := by
  intro x y b e g
  apply h (a::x) (a::y) b
  · exact ⟨.inr rfl,e⟩
  simp only [rank]
  split <;> omega

theorem mass_le : mass w k p ≤ number w k := by
  rw [←size]
  exact List.length_filter_le _ _

theorem mass_cons :
    mass (u::w) k p = mass w k (atLetter 0 p) + colored u w (k-1) p := by
  simp [mass,layer,List.filter_append,List.filter_map,Function.comp_def,colored]
  rfl

theorem more :
    colored (u+1) w k p = mass w k (atLetter (u+1) p) + colored u w k p := by
  simp [mass,colored,colors,List.filter_append,List.filter_map,Function.comp_def]
  rfl

theorem room (h : Raise p q) :
    u * mass w k (atLetter 0 p) ≤ colored u w k q := by
  induction u
  · simp [colored,colors]
  rename_i u ih
  rw [more,Nat.succ_mul,Nat.add_comm]
  apply Nat.add_le_add _ ih
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist distinct)
  intro x e
  obtain ⟨a,c⟩ := List.mem_filter.mp e
  exact List.mem_filter.mpr ⟨a,h (0::x) ((u+1)::x) c ⟨.inl rfl,refl _⟩ (by simp [rank]; omega)⟩

theorem extend (h : ∀ a, mass w (k-1) (atLetter a p) * number w k ≤
    mass w k (atLetter a q) * number w (k-1)) :
    colored u w (k-1) p * number w k ≤ colored u w k q * number w (k-1) := by
  induction u
  · simp [colored,colors]
  rename_i u ih
  rw [more,more,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (h _) ih

theorem fraction (z : Proper w) (h : Raise p q) (k : Int) :
    mass w k p * number w (k+1) ≤ mass w (k+1) q * number w k := by
  induction w generalizing p q k
  · have m := mass_le (w:=[]) (k:=k) (p:=p)
    simp only [number] at m ⊢
    split <;> split <;> simp_all <;> omega
  rename_i u w ih
  by_cases e : k < 0
  · have y : mass (u::w) k p = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans mass_le
      (Nat.le_of_eq (outside (.inl e))))
    simp [y]
  by_cases y : (w.length : Int) < k
  · have a : number (u::w) (k+1) = 0 := outside (.inr (by simp; omega))
    simp [a]
  rw [mass_cons,mass_cons,number,number,Int.add_sub_cancel]
  apply merge (positive z.parts.2 (by omega) (by omega)) (shapes w (Int.le_refl k))
  · exact ih z.parts.2 (h.fixed 0) k
  · apply extend
    intro a
    simpa using ih z.parts.2 (h.fixed a) (k-1)
  exact room h

end Pinwheel.Collective.Stars
