import Pinwheel.Collective.FlowOne

/-! A pair property of the code alone forces every surjective one-hold
transformation to be the identity. No limit on duration or workspace. -/
namespace Pinwheel.Collective.Flow

open Revival (Live)

variable {ι κ α : Type} {t : Live ι → Live ι} {code : α → Live ι} {f : α → α}

def Rich (code : α → Live ι) :=
  ∀ i j, ∃ x, code x i = true ∧ code x j = true ∧ code x ≠ Revival.full

def direct (ι : Type) (x : Live κ) : Live (ι ⊕ κ) := Sum.elim (fun _ => true) x

def Three (κ : Type) := ∀ i j : κ, ∃ k, k ≠ i ∧ k ≠ j

theorem rigid (h : thin t) (k : Rich code) (cover : ∀ y, ∃ x, t (code x) = code y) :
    ∀ x, t (code x) = code x := by
  rcases h with h|⟨i,j,e⟩
  · intro x
    obtain ⟨y,m⟩ := cover x
    rcases h (code y) with p|p
    · rw [←m,p]
      exact p
    have a := m.symm.trans p
    exact (h (code x)).elim id (fun r => r.trans a.symm)
  obtain ⟨x,a,b,c⟩ := k i j
  obtain ⟨y,m⟩ := cover x
  rw [← m] at a b c
  exact (c (e _ a b)).elim

theorem direct_rich (ι : Type) (d : κ) (h : Three κ) : Rich (direct (κ:=κ) ι) := by
  classical
  intro i j
  let bit : ι ⊕ κ → κ := Sum.elim (fun _ => d) id
  obtain ⟨k,a,b⟩ := h (bit i) (bit j)
  let x : Live κ := fun l => decide (k ≠ l)
  have y (u : ι ⊕ κ) (r : k ≠ bit u) : direct ι x u = true := by
    cases u <;> simp_all [direct,x,bit]
  refine ⟨x,y i a,y j b,?_⟩
  intro e
  have z := congrFun e (.inr k)
  simp [direct,x,Revival.full] at z

theorem direct_rigid (d : κ) (h : Three κ) {u : Live (ι ⊕ κ) → Live (ι ⊕ κ)} (k : thin u)
    {r : Live κ → Live κ} (e : Function.Surjective r) (q : ∀ x, u (direct ι x) = direct ι (r x)) :
    r = id := by
  have y (z : Live κ) : ∃ x, u (direct ι x) = direct ι z := by
    obtain ⟨x,rfl⟩ := e z
    exact ⟨x,q x⟩
  funext x i
  exact congrFun ((q x).symm.trans (rigid k (direct_rich ι d h) y x)) (.inr i)

end Pinwheel.Collective.Flow
