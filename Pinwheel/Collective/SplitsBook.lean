import Pinwheel.Collective.RadixTimed

/-! Binary codebooks. Level zero is the last test before the blank. -/
namespace Pinwheel.Collective.Splits

open Radix

abbrev Book := Nat → Nat → Bool

variable {f : Book} {w n k r i j p q : Nat} {d : Nat → Nat}

def send (f : Book) : Nat → Contest Nat
  | 0 => []
  | w+1 => f w :: send f w

def readback (xs : Contest Nat) (k i : Nat) :=
  (xs.reverse[k]?.getD (fun _ => false)) i

structure Cut (f : Book) (w i j k : Nat) : Prop where
  fits : k < w
  high : ∀ r, k < r → r < w → f r i = f r j
  left : f k i = false
  right : f k j = true

theorem length (f : Book) (w : Nat) : (send f w).length = w := by
  induction w <;> simp [send, *]

theorem lookup (f : Book) (e : k < w) : (send f w).reverse[k]? = some (f k) := by
  induction w
  · omega
  rename_i w ih
  rw [send,List.reverse_cons]
  by_cases b : k < w
  · rw [List.getElem?_append_left (by simpa [length]), ih b]
  · rw [List.getElem?_append_right (by simp [length]; omega)]
    simp [length,show k = w by omega]

theorem back (xs : Contest Nat) : send (readback xs) xs.length = xs := by
  apply List.reverse_inj.mp
  apply List.ext_getElem?
  intro k
  by_cases e : k < xs.length
  · rw [lookup _ e]
    unfold readback
    simp [e]
  · rw [List.getElem?_eq_none (by simp [length]; omega),List.getElem?_eq_none (by simp; omega)]

theorem last (e : k < w+1) : Cut f (w+1) i j k ↔
    (k=w ∧ f w i = false ∧ f w j = true) ∨ (f w i = f w j ∧ Cut f w i j k) := by
  constructor
  · intro a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with eq|lt
    · subst k; exact .inl ⟨rfl,a.left,a.right⟩
    exact .inr ⟨a.high w lt (by omega),lt,fun r lo hi => a.high r lo (by omega),a.left,a.right⟩
  · rintro (⟨rfl,b,c⟩|⟨h,a⟩)
    · exact ⟨e,by intro r lo hi; omega,b,c⟩
    refine ⟨e,?_,a.left,a.right⟩
    intro r lo hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · subst r; exact h
    · exact a.high _ lo lt

theorem exact_cut : Cut f w i j k ↔
    score (send f w) i < score (send f w) j ∧ width (send f w) i j = k+1 := by
  induction w
  · exact iff_of_false (fun e => Nat.not_lt_zero _ e.fits)
      (fun h => Nat.lt_irrefl 0 (by simpa [send,score,Radix.read,value] using h.1))
  rename_i w ih
  have hi := Radix.range (send f w) i
  have hj := Radix.range (send f w) j
  have bound := room (send f w) i j
  rw [length] at hi hj bound
  by_cases e : k < w+1
  · rw [last e,send,score_cons,score_cons,size_cons,length,ih]
    cases f w i <;> cases f w j <;> simp <;> omega
  · have h : ¬ Cut f (w+1) i j k := fun a => e a.fits
    have b := room (send f (w+1)) i j
    rw [length] at b
    simp [h,show width (send f (w+1)) i j ≠ k+1 by omega]

theorem clock (xs : Contest Nat) :
    Cut (readback xs) xs.length i j k ↔ score xs i < score xs j ∧ width xs i j = k+1 := by
  rw [exact_cut,back]

end Pinwheel.Collective.Splits
