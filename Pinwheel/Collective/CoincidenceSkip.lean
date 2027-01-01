import Pinwheel.Collective.CoincidenceSignatures

/-! Charge nothing for a blank slot in the rectangle certificate. Keep it in the time budget. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
variable {n k m p : Nat} {x y z : Label} {l r : List Box}
variable {b : Banks} {bs : List Banks}

def useful (bs : List Banks) := (bs.map pairs).filter fun l => !l.isEmpty

def price (bs : List Banks) := bs.map fun b => 4+5*size b

theorem skip : Rectangle.read (useful bs) x y = parity bs x y := by
  induction bs
  · rfl
  rename_i b bs ih
  change Rectangle.read ((pairs b :: bs.map pairs).filter _) x y = _
  unfold useful at ih
  rw [List.filter_cons,parity,←bothYes,←ih]
  cases pairs b <;> simp [Rectangle.read,Rectangle.active]

theorem retained (h : Solves n bs) : 2^n ≤ (Rectangle.entries (useful bs)).prod := by
  apply Rectangle.product
  intro x y a c
  rw [skip,h x y a c]

theorem totalPrice : (price bs).sum = 4*bs.length+5*pay bs := by
  induction bs
  · rfl
  rename_i b bs ih
  unfold price pay at ih ⊢
  simp only [List.length_cons,List.map_cons,List.sum_cons,ih]
  omega

end Pinwheel.Collective.Coincidence
