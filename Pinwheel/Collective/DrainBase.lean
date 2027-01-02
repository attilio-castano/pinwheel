import Pinwheel.Collective.Drain

/-! The low tail from phase zero with arbitrary positive budgets.
Write a and b for surplus credits beyond the last one on each side. -/
namespace Pinwheel.Collective.Feedback.Drain

variable (a b : Nat)

theorem lastRight : Left (start a 0) (3+6*a) := by
  match a with
  | 0 | 1 | 2 | 3 => decide +kernel
  | a+4 =>
    rw [show 3+6*(a+4) = 25+(2+6*a) by omega]
    have path := Left.alone a (show after (start 4 0) 25 = cOnly 0 by decide +kernel)
    simpa only [extra,start,Nat.zero_add] using path

theorem left : Left (start a b) (3+6*a) := by
  induction b generalizing a
  · exact lastRight a
  rename_i b ih
  match a with
  | 0 => simpa only [extra,start,Nat.zero_add] using
      Left.more (b+1) (show Left (start 0 0) 3 by decide +kernel) (by decide +kernel)
  | 1 => simpa only [extra,start,Nat.zero_add] using
      Left.more (b+1) (show Left (start 1 0) 9 by decide +kernel) (by decide +kernel)
  | a+2 =>
    rw [show 3+6*(a+2) = 12+(3+6*a) by omega]
    exact (ih a).skip (period a b)

theorem firstLeft : Right (start 0 b) (19+11*b) := by
  rw [show 19+11*b = 10+(9+11*b) by omega]
  have path := Right.alone b (show after (start 0 0) 10 = eOnly 0 by decide +kernel)
  simpa only [start,extra,Nat.zero_add] using path

theorem secondLeft : Right (start 1 (b+1)) (20+11*(b+1)) := by
  rw [show 20+11*(b+1) = 22+(9+11*b) by omega]
  have path := Right.alone b (show after (start 1 1) 22 = eOnly 0 by decide +kernel)
  simpa only [start,extra,Nat.zero_add] using path

theorem firstRight : Right (start (a+1) 0) 20 := by
  match a with
  | 0 | 1 | 2 => decide +kernel
  | a+3 => simpa only [extra,start,Nat.zero_add] using
      Right.more a (show Right (start 4 0) 20 by decide +kernel) (by decide +kernel)

theorem right :
    Right (start a b) (19+11*b+min (b+1) ((a+1)/2)) := by
  induction b generalizing a
  · cases a
    · exact firstLeft 0
    rename_i a
    rw [show 19+11*0+min (0+1) ((a+1+1)/2) = 20 by omega]
    exact firstRight a
  rename_i b ih
  match a with
  | 0 => simpa using firstLeft (b+1)
  | 1 =>
    rw [show 19+11*(b+1)+min (b+1+1) ((1+1)/2) = 20+11*(b+1) by omega]
    exact secondLeft b
  | a+2 =>
    rw [show 19+11*(b+1)+min (b+1+1) ((a+2+1)/2) =
      12+(19+11*b+min (b+1) ((a+1)/2)) by omega]
    exact (ih a).skip (period a b)

theorem zero : both (start a b) (5+6*a) (21+11*b+min (b+1) ((a+1)/2)) := by
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show 5+6*a-2 = 3+6*a by omega]
    exact left a b
  rw [show 21+11*b+min (b+1) ((a+1)/2)-2 = 19+11*b+min (b+1) ((a+1)/2) by omega]
  exact right a b

end Pinwheel.Collective.Feedback.Drain
