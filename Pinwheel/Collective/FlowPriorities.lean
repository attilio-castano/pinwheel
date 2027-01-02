import Pinwheel.Collective.FlowRosterState

/-! Protect is a stable priority filter. The surviving sites agree on every
protection bit. A global winner remains a winner in every subset containing it. -/
namespace Pinwheel.Collective.Flow.Four

open Screen

variable {ι : Type} {g : List ι} {x y a : Mask ι} {i j d : ι}
  {w v : List (Mask ι)}

def choose (g : List ι) (x a : Mask ι) : Mask ι :=
  if seen g x a then fun i => x i && a i else x

def top (g : List ι) (w : List (Mask ι)) (x : Mask ι) := w.foldl (choose g) x

def tied (w : List (Mask ι)) (i j : ι) := ∀ a ∈ w, a i = a j

def active (x : Mask ι) := ∃ i, x i = true

theorem cons : top g (a::w) x = top g w (choose g x a) := rfl

theorem subset (u : choose g x a i = true) : x i = true := by
  unfold choose at u
  split at u <;> simp_all

theorem part (u : top g w x i = true) : x i = true := by
  induction w generalizing x
  · exact u
  rename_i a w ih
  exact subset (a:=a) (g:=g) (ih u)

theorem inhabited (u : active x) : active (choose g x a) := by
  unfold choose
  split
  · rename_i e
    obtain ⟨k,_,v,l⟩ := seen_iff.mp e
    exact ⟨k,by simp [v,l]⟩
  exact u

theorem remains (u : active x) : active (top g w x) := by
  induction w generalizing x
  · exact u
  rename_i a w ih
  rw [cons]
  exact ih (inhabited u)

theorem wins (c : Covers g) :
    choose g x a i = true ↔ x i = true ∧ a i = seen g x a := by
  have h (u : x i = true) (e : a i = true) : seen g x a = true :=
    seen_iff.mpr ⟨i,c i,u,e⟩
  cases v : seen g x a <;> simp [choose,v] <;> grind

theorem winners (c : Covers g) (u : top g w x i = true) (e : top g w x j = true) :
    tied w i j := by
  induction w generalizing x
  · simp [tied]
  rename_i a w ih
  rw [cons] at u e
  have h := (wins c).mp (part u)
  have k := (wins c).mp (part e)
  intro b t
  rcases List.mem_cons.mp t with rfl|t
  · exact h.2.trans k.2.symm
  exact ih u e _ t

theorem join (c : Covers g) (u : top g w x i = true) (q : tied w i j) (e : x j = true) :
    top g w x j = true := by
  induction w generalizing x
  · exact e
  rename_i a w ih
  rw [cons] at u ⊢
  have h := (wins c).mp (part u)
  apply ih u (fun b m => q b (.tail _ m))
  exact (wins c).mpr ⟨e,(q _ List.mem_cons_self).symm.trans h.2⟩

theorem best (c : Covers g) (u : top g w y i = true) (e : x i = true)
    (l : ∀ k, x k = true → y k = true) : top g w x i = true := by
  induction w generalizing x y
  · exact e
  rename_i a w ih
  rw [cons] at u ⊢
  have h := (wins c).mp (part u)
  have z : seen g x a = seen g y a := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro s
      obtain ⟨k,m,t,p⟩ := seen_iff.mp s
      exact seen_iff.mpr ⟨k,m,l _ t,p⟩
    intro s
    exact seen_iff.mpr ⟨i,c i,e,h.2.trans s⟩
  apply ih u ((wins c).mpr ⟨e,h.2.trans z.symm⟩)
  intro k t
  obtain ⟨b,v⟩ := (wins c).mp t
  exact (wins c).mpr ⟨l _ b,v.trans z⟩

end Pinwheel.Collective.Flow.Four
