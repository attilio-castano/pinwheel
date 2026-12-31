import Pinwheel.Collective.ColorsLoss

/-! With three represented starts and the fourth as spare, every
returning block ending at R has an even number of P flags. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

theorem even (ok : Returns 3 u) : u.count true % 2 = 0 := by
  generalize len : u.length = m
  induction m using Nat.strongRecOn generalizing u
  rename_i m ih
  rcases ok.first (by decide) with rfl | ⟨v,p,rfl | rfl | rfl⟩
  · rfl
  · simpa using ih v.length (by simp at len; omega) p rfl
  · have := ih v.length (by simp [cell] at len; omega) p rfl
    rw [List.count_append,show (cell .swap).count true = 2 by decide]
    omega
  have := ih v.length (by simp [on] at len; omega) p rfl
  rw [List.count_append,show (on (3+1)).count true = 4 by decide]
  omega

theorem even_stop (h : m%2 = 0) : Returns 3 (on m ++ [false]) := by
  induction m using Nat.strongRecOn
  rename_i m ih
  by_cases lt : m < 4
  · have cases : m = 0 ∨ m = 2 := by omega
    rcases cases with rfl | rfl
    · exact rotates (by decide)
    exact swap_returns (by decide)
  rw [show on m = on (3+1) ++ on (m-4) by
    rw [on,on,on,List.replicate_append_replicate,show 3+1+(m-4) = m by omega],List.append_assoc]
  exact (lap_returns (by decide : 3 ≤ 3)).seq (ih (m-4) (by omega) (by omega))

theorem localPower (w : Word n) (run : read w full = on w.length)
    (odd : w.length%2 ≠ 0)
    (other : ∀ x, x ≠ full → Returns 3 (read w x ++ [false])) :
    2^n ≤ w.length+1 := by
  apply power (c := 0)
  intro x
  constructor
  · rintro rfl
    simp [hits,run,on]
    omega
  intro ne
  have := even (other x ne)
  simpa [hits] using this

theorem exponential (h : Selective 3 w) : 2^n ≤ w.length := by
  generalize len : w.length = m
  induction m using Nat.strongRecOn generalizing w
  rename_i m ih
  rcases firstRun w with endOnly | ⟨a,b,rfl,run⟩
  · obtain ⟨i,j,p,q,ne,eq⟩ := h.1
    rw [endOnly] at eq
    exact absurd (pass_unique (by decide : 3 ≤ 3) (by omega) (by omega) eq) ne
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have other (x) (ne : x ≠ full) : Returns 3 ((read a x ++ [false]) ++ read b x) := by
    simpa only [stopRead] using h.2 x ne
  by_cases clear : a.length%2 = 0
  · have bad := h.1
    rw [stopRead,run] at bad
    refine Nat.le_trans (ih b.length (by omega) (w := b) ⟨bad.tail (even_stop clear),?_⟩ rfl) (by omega)
    intro x ne
    exact (cut (by decide) (other x ne)).tail (other x ne)
  have := localPower a run clear (fun x ne => cut (by decide) (other x ne))
  omega

end Pinwheel.Collective.Colors
