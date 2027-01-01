import Pinwheel.Collective.AlphabetDuel

/-! An isolated sender has only its variable singleton offers to transmit its fields. -/
namespace Pinwheel.Collective.Alphabet

variable {i j l m u w x y p q v : Nat} {r : Nat → Nat}
  {t : Mask} {xs : List Mask}

def answer (xs : List Mask) (i x : Nat) := xs.map fun t => t.offer i x

def Separates (xs : List Mask) (i v : Nat) :=
  ∀ x, x < 2^v → ∀ y, y < 2^v → answer xs i x = answer xs i y → x = y

open Classical in
noncomputable def useful (i : Nat) (t : Mask) := decide (¬ Fixed t i)

noncomputable def free (xs : List Mask) (i : Nat) := (xs.filter (useful i)).length

noncomputable def send (xs : List Mask) (i x : Nat) : Admit.Message (free xs i) :=
  fun j => ((xs.filter (useful i)).get j).offer i x

theorem row (e : send xs i x = send xs i y) : answer xs i x = answer xs i y := by
  apply List.map_congr_left
  intro t ht
  by_cases v : Fixed t i
  · exact v x y
  have a : t ∈ xs.filter (useful i) := List.mem_filter.mpr ⟨ht,by simp [useful,v]⟩
  obtain ⟨n,rfl⟩ := List.mem_iff_get.mp a
  exact congrFun e n

theorem allowance (h : Separates xs i v) : v ≤ free xs i := by
  have e : 2^v ≤ 2^free xs i := by
    apply Rounds.bitCost (p:=1) (fun x : Fin (2^v) => Admit.binary (send xs i x.val))
    intro x y a
    exact Fin.ext (h _ x.isLt _ y.isLt (row (Admit.binary_inj a)))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

theorem free_cons (t : Mask) (xs : List Mask) (i : Nat) :
    free (t::xs) i ≤ free xs i + 1 := by
  simp only [free,List.filter_cons]
  split <;> simp

theorem free_drop (zs : List Mask) (e : Fixed t i) : free (t::zs) i = free zs i := by
  simp [free,useful,e]

end Pinwheel.Collective.Alphabet
