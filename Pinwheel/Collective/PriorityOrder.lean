import Pinwheel.Collective.RadixCompare
import Pinwheel.Collective.PriorityProgram

/-! Each partial election orders the occupied blocks by their tested high bits. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}
  {p : ι → Entry}

theorem available (hi : i ∈ g) (inside : Inside p g n) (lim : used r n ≤ 2^w) :
    base r (p i).rank + 2^r (p i).rank ≤ 2^w := by
  rw [← used_step]
  exact Nat.le_trans (ordered _ (inside i hi)) lim

theorem small (hi : i ∈ g) (inside : Inside p g n) (lim : used r n ≤ 2^w) :
    base r (p i).rank < 2^w := by
  have a := available hi inside lim
  have h := Nat.two_pow_pos (r (p i).rank)
  omega

theorem before (r : Nat → Nat) (lt : x < y) : base r x < base r y := by
  have a := disjoint r lt
  have h := Nat.two_pow_pos (r x)
  omega

theorem increasing (r : Nat → Nat) (le : x ≤ y) : base r x ≤ base r y := by
  rcases Nat.eq_or_lt_of_le le with e|e
  · simp [e]
  · exact Nat.le_of_lt (before _ e)

theorem early (hi : i ∈ g) (inside : Inside p g n) (lim : used r n ≤ 2^(k+w)) :
    score (keys (block r p k w)) i = base r (p i).rank / 2^k := by
  rw [number]
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← Nat.pow_add,Nat.add_comm w]
  exact small hi inside lim

theorem highest (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^(k+w)) :
    best g initial (keys (block r p k w)) = base r (p i).rank / 2^k := by
  have h : Active g initial := ⟨i,a.1,rfl⟩
  have b : Live (run g initial (keys (block r p k w))).finish i := by
    apply (wins h a.1).mpr
    refine ⟨rfl,?_⟩
    intro j hj _
    rw [early hj inside lim,early a.1 inside lim]
    exact Nat.div_le_div_right (increasing r (a.2 j hj))
  exact ((tied h a.1).mp b).2.symm.trans (early a.1 inside lim)

theorem field_only (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^(k+w))
    (lo : k ≤ r (p i).rank) (hj : j ∈ g) :
    score (keys (block r p k w)) j = best g initial (keys (block r p k w)) ↔
      (p j).rank = (p i).rank := by
  rw [early hj inside lim,highest a inside lim]
  rcases Nat.eq_or_lt_of_le (a.2 j hj) with eq|lt
  · simp [eq]
  obtain ⟨l,_,s⟩ := level (before r lt) (small a.1 inside lim)
  have b := (s.both (disjoint r lt) (Alphabet.aligned r _)).2
  have e := s.lower k (Nat.le_trans lo b)
  omega

end Pinwheel.Collective.Priority
