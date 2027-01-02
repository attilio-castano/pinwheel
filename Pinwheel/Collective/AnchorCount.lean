import Pinwheel.Collective.AnchorRange

/-! The short range admits at most 2^b - 1 distinct transcripts. Pick one new past. -/
namespace Pinwheel.Collective.Anchor

open Alphabet

variable {q b x y z k i j n m p t : Nat}

theorem separated (h : Short x b k y) (a : Short x b k z)
    (old : y / 2^b = x / 2^b) (other : z / 2^b ≠ x / 2^b) :
    pack x b k y ≠ pack x b k z := by
  intro eq
  have f := h.flipped old
  rw [eq,pack,if_neg other,Nat.testBit_mod_two_pow] at f
  simp [h.low old,a.one] at f

theorem restore {q : Nat} (s : y/q = z/q) (a : y%q = z%q) : y = z := by
  have u := Nat.div_add_mod y q
  rw [s,a,Nat.div_add_mod] at u
  exact u.symm

theorem unique (h : Short x b k y) (a : Short x b k z)
    (e : pack x b k y = pack x b k z) : y = z := by
  by_cases old : y / 2^b = x / 2^b
  · by_cases second : z / 2^b = x / 2^b
    · apply restore (old.trans second.symm)
      rw [pack,pack,if_pos old,if_pos second] at e
      have u := congrArg (· ^^^ 2^k) e
      simpa [Nat.xor_assoc] using u
    · exact False.elim (separated h a old second e)
  · by_cases second : z / 2^b = x / 2^b
    · exact False.elim (separated a h second old e.symm)
    · rw [pack,pack,if_neg old,if_neg second] at e
      exact restore ((h.second old).1.trans (a.second second).1.symm) e

theorem finite {f : Fin n → Fin m} (inj : Function.Injective f) : n ≤ m := by
  have distinct : ((List.finRange n).map f).Nodup := List.Pairwise.map f
    (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange n)
  have h := List.Nodup.length_le_of_subset (l₂ := List.finRange m) distinct
    (fun a _ => List.mem_finRange a)
  simpa using h

theorem reach {f : Fin (2^b) → Nat} (inj : Function.Injective f)
    (more : ∀ j, x < f j) (zero : x.testBit k = false)
    (one : ∀ j, (f j).testBit k = true) :
    ∃ j, goal (2^b) x ≤ f j + 1 := by
  by_cases h : ∃ j, goal (2^b) x ≤ f j + 1
  · exact h
  have a : ∀ j, Short x b k (f j) := fun j =>
    ⟨zero,one j,more j,Nat.lt_of_not_le fun le => h ⟨j,le⟩⟩
  let g : Fin (2^b) → Fin (2^b-1) := fun j => ⟨_,(a j).fits⟩
  have u := finite (f:=g) (fun i j e => inj (unique (a i) (a j) (congrArg Fin.val e)))
  have := Nat.two_pow_pos b
  omega

theorem initial {f : Fin (2^b) → Nat} (inj : Function.Injective f) :
    ∃ j, 2^b ≤ f j + 1 := by
  by_cases h : ∃ j, 2^b ≤ f j + 1
  · exact h
  have a : ∀ j, f j < 2^b-1 := by
    intro j
    have z : ¬ 2^b ≤ f j + 1 := fun le => h ⟨j,le⟩
    omega
  let g : Fin (2^b) → Fin (2^b-1) := fun j => ⟨_,a j⟩
  have u := finite (f:=g) (fun _ _ e => inj (congrArg Fin.val e))
  have := Nat.two_pow_pos b
  omega

end Pinwheel.Collective.Anchor
