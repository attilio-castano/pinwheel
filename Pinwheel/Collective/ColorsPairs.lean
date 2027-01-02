import Pinwheel.Collective.ColorsFour

/-! An even run may end at the far right. Closing it with one R restores the panel. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

inductive Paired : List Bool → Prop
  | nil : Paired []
  | gap {u : List Bool} : Paired u → Paired (false::u)
  | duo {u : List Bool} : Paired u → Paired (true::true::u)

theorem Paired.seq (hu : Paired u) (hv : Paired v) : Paired (u++v) := by
  induction hu
  · exact hv
  · exact .gap (by assumption)
  exact .duo (by assumption)

theorem Paired.rev (h : Paired u) : Paired u.reverse := by
  induction h
  · exact .nil
  · rename_i u ih
    rw [List.reverse_cons]
    exact ih.seq (.gap .nil)
  rename_i u ih
  rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
  exact ih.seq (.duo .nil)

theorem Paired.on (h : m%2 = 0) : Paired (Cycle.on m) := by
  induction m using Nat.strongRecOn
  rename_i m ih
  by_cases z : m = 0
  · subst m
    exact .nil
  have enough : 2 ≤ m := by omega
  have sub := ih (m-2) (by omega) (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2,by omega⟩
  rw [Cycle.on,List.replicate_succ,List.replicate_succ]
  exact .duo sub

theorem Paired.close (h : Paired u) :
    Returns 3 (u++[false]) ∧ Returns 3 (true::true::(u++[false])) := by
  induction h
  · exact ⟨rotates (by decide),swap_returns (by decide)⟩
  · rename_i u ih
    exact ⟨(rotates (by decide : 3 ≤ 3)).seq ih.1,(swap_returns (by decide : 3 ≤ 3)).seq ih.1⟩
  rename_i u ih
  exact ⟨ih.2,(lap_returns (by decide : 3 ≤ 3)).seq ih.1⟩

theorem oddLost (h : m%2 = 1) : Lost 3 (on m ++ [false]) := by
  induction m using Nat.strongRecOn
  rename_i m ih
  by_cases lt : m < 4
  · have cases : m = 1 ∨ m = 3 := by omega
    rcases cases with rfl | rfl <;> exact ⟨0,2,by decide,by decide,by decide,rfl⟩
  rw [show on m = on (3+1) ++ on (m-4) by
    rw [on,on,on,List.replicate_append_replicate,show 3+1+(m-4) = m by omega],List.append_assoc]
  exact (ih (m-4) (by omega) (by omega)).prefix (lap_returns (by decide))

end Pinwheel.Collective.Colors
