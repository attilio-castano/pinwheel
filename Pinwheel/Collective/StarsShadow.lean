import Pinwheel.Collective.StarsMass

/-! Include every signature above an enrolled name. The strict part of this set
can cover all the earlier ranks without using a newly enrolled name. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat}
  {x y z : Name} {l : Family} {p q : Name → Bool}

def Antichain (l : Family) := ∀ x ∈ l, ∀ y ∈ l, below x y → x = y

def enrolled (l : Family) (x : Name) := decide (x ∈ l)

def Above (l : Family) (x : Name) := ∃ y ∈ l, below y x

noncomputable def lit (l : Family) (x : Name) : Bool := by
  classical
  exact decide (Above l x)

noncomputable def strict (l : Family) (x : Name) := lit l x && !enrolled l x

def counted (l : Family) (w : List Nat) (k : Int) := (layer w k).filter (enrolled l)

theorem trans (a : below x y) (b : below y z) : below x z := by
  induction x generalizing y z
  · cases y <;> cases z <;> simp_all [below]
  rename_i c x ih
  cases y <;> cases z <;> simp [below] at *
  exact ⟨by grind,ih a.2 b.2⟩

theorem weight (a : below x y) : rank x ≤ rank y ∧ (rank x = rank y → x = y) := by
  induction x generalizing y
  · cases y <;> simp_all [below]
  rename_i c x ih
  cases y
  · contradiction
  rename_i v y
  obtain ⟨b,e⟩ := ih (show below x y from a.2)
  rw [below] at a
  simp only [rank]
  grind

theorem layer_exact : Antichain (layer w k) := by
  intro x ex y ey a
  exact (weight a).2 ((mem_layer.mp ex).2.trans (mem_layer.mp ey).2.symm)

theorem light : lit l x = true ↔ Above l x := by
  simp [lit]

theorem reach (h : Antichain l) : Raise (lit l) (strict l) := by
  intro x y p e k
  obtain ⟨v,m,q⟩ := light.mp p
  have w := trans q e
  have n : y ∉ l := by
    intro yes
    have z := h _ m _ yes w
    have u := (weight q).1
    rw [z] at u
    omega
  exact Bool.and_eq_true_iff.mpr ⟨light.mpr ⟨v,m,w⟩,by simp [enrolled,n]⟩

theorem shadow_count (xs : Family) :
    (xs.filter (lit l)).length =
    (xs.filter (strict l)).length + (xs.filter (enrolled l)).length := by
  have h := (List.filter_append_perm (fun x => !enrolled l x) (xs.filter (lit l))).length_eq
  simp only [List.length_append,List.filter_filter,Bool.not_not] at h
  have same : (fun a => lit l a && enrolled l a) = enrolled l := by
    funext a
    by_cases m : a ∈ l
    · have b : lit l a = true := light.mpr ⟨a,m,refl a⟩
      simp [enrolled,m,b]
    simp [enrolled,m]
  simp only [Bool.and_comm _ (lit l _)] at h
  rw [same] at h
  exact h.symm

theorem bill : mass w k (lit l) = mass w k (strict l) + (counted l w k).length := by
  exact shadow_count _

end Pinwheel.Collective.Stars
