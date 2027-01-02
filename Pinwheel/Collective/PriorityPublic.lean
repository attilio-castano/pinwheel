import Pinwheel.Collective.PriorityDigits

/-! The winning block and the OR of all tied payloads are present in the same public trace. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}
  {p : ι → Entry}

def answer (r : Nat → Nat) (p : ι → Entry) (g : Group ι) (w : Nat) :=
  Anchor.seen g initial ((code r p w).map packet)

def flags (p : ι → Entry) (g : Group ι) (z k : Nat) :=
  g.any (fun j => decide ((p j).rank = z) && (p j).payload.testBit k)

theorem leader (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^(k+w)) :
    Live (run g initial (keys (block r p k w))).finish i := by
  have h : Active g initial := ⟨i,a.1,rfl⟩
  rw [tied h a.1,early a.1 inside lim,highest a inside lim]
  exact ⟨rfl,rfl⟩

theorem public_at (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^(k+1+w)) :
    (answer r p g (k+1+w)).testBit k =
      if k < r (p i).rank then flags p g (p i).rank k else (base r (p i).rank).testBit k := by
  have v := valid (s:=initial) inside lim
  have h : Active g initial := ⟨i,a.1,rfl⟩
  have z := leader a inside lim
  have bestAt : Live (run g initial (keys (code r p (k+1+w)))).finish i := by
    apply leader a inside
    simpa using lim
  apply Bool.eq_iff_iff.mpr
  unfold answer
  rw [slot_at] at v bestAt ⊢
  have take := record_bit g initial (block r p (k+1) w) (code r p k) (slot r p k)
  rw [code_size] at take
  rw [take]
  split
  · rename_i lo
    have won := ((tied h a.1).mp z).2
    rw [flags_at h v a.1 rfl won (by simpa [slot] using lo)]
    rw [flags,List.any_eq_true]
    apply exists_congr
    intro j
    by_cases hj : j ∈ g
    · rw [field_only a inside lim lo hj]
      simp [Live,initial,muted,slot]
    · simp [hj]
  · rename_i lo
    exact split_bit h v a.1 bestAt z (by simp [slot,lo])

theorem public_bit (a : Top p g i) (inside : Inside p g n) (lim : used r n ≤ 2^w) (lt : k < w) :
    (answer r p g w).testBit k =
      if k < r (p i).rank then flags p g (p i).rank k else (base r (p i).rank).testBit k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lt
  exact public_at a inside lim

end Pinwheel.Collective.Priority
