import Pinwheel.Collective.OptionsBlock

/-! Number the windows from zero and reserve n for no solution.
Peeling off the final row lets us change the speaker inside it. -/
namespace Pinwheel.Collective.Options

open Classical Crossing
open Formula (Offer Table usable available)

variable {n k h m : Nat} {a b : Offer m} {s : Bool}

def MinAt (f : Fin n → Prop) (j : Nat) :=
  j ≤ n ∧ (∀ i, f i → j ≤ i.val) ∧ ∀ lt : j < n, f ⟨j,lt⟩

theorem hasMin (f : Fin n → Prop) : ∃ j, MinAt f j := by
  let p (t : Nat) := t = n ∨ ∃ h : t < n, f ⟨t,h⟩
  obtain ⟨j,hi,le⟩ := Pooling.leastOf p n (Or.inl rfl)
  refine ⟨j,le _ (Or.inl rfl),fun i h => le _ (Or.inr ⟨i.isLt,h⟩),?_⟩
  intro lt
  rcases hi with eq|⟨_,hit⟩
  · omega
  exact hit

noncomputable def earliest (f : Fin n → Prop) := Classical.choose (hasMin f)

noncomputable def date (x y : Table n k m) :=
  earliest (fun i => ∀ b, usable m (x i b) (y i b))

theorem earliest.min (f : Fin n → Prop) : MinAt f (earliest f) := by
  exact Classical.choose_spec (hasMin f)

theorem date.exists (x y : Table n k m) : date x y < n ↔ available n k m x y := by
  unfold date available
  let f := fun i => ∀ b, usable m (x i b) (y i b)
  have best := earliest.min f
  refine ⟨fun lt => ⟨_,best.2.2 lt⟩,?_⟩
  rintro ⟨i,h⟩
  exact Nat.lt_of_le_of_lt (best.2.1 _ h) i.isLt

theorem earliest.last (f : Fin (n+1) → Prop) :
    earliest f = if earliest (fun i : Fin n => f i.castSucc) < n then
      earliest (fun i : Fin n => f i.castSucc) else if f (Fin.last n) then n else n+1 := by
  let g := fun i : Fin n => f i.castSucc
  obtain ⟨lo,all,yes⟩ := min f
  obtain ⟨le,each,hit⟩ := min g
  have prior (lt : earliest f < n) : earliest g ≤ earliest f :=
    each ⟨earliest f,lt⟩ (yes (by omega))
  have early (lt : earliest g < n) : earliest f ≤ earliest g :=
    all (Fin.castSucc ⟨earliest g,lt⟩) (hit lt)
  change earliest f = if earliest g < n then earliest g else _
  split
  · have := early (by assumption); have := prior (by omega); omega
  split
  · have last : earliest f ≤ n := all _ (by assumption : f (Fin.last n))
    by_cases lt : earliest f < n
    · have := prior lt; omega
    omega
  rename_i no
  have notEq : earliest f ≠ n := by
    intro eq
    apply no
    have haveLast := yes (by omega)
    exact (show (⟨earliest f,by omega⟩ : Fin (n+1)) = Fin.last n from Fin.ext eq) ▸ haveLast
  by_cases lt : earliest f < n
  · have := prior lt; omega
  omega

end Pinwheel.Collective.Options
