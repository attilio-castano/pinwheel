import Pinwheel.Collective.CancelStall

/-! Every completed path determines the input score at every pair. A completed one-pair-at-a-time path certifies realizability. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

variable [DecidableEq ι] {c e : ι → ι → Nat}

omit [DecidableEq ι] in
theorem checks.unique (a : checks xs c r v) (b : checks xs e r v)
    (p : i ∈ xs) (q : j ∈ xs) (d : i ≠ j) (no : ¬r i j) : c i j = e i j := by
  induction v generalizing r
  · exact absurd (a i p j q d) no
  rename_i u v ih
  by_cases k : touched u i j
  · exact (a.1 i p j q d no k).symm.trans (b.1 i p j q d no k)
  exact ih a.2 b.2 (fun h => h.elim no k)

theorem realizes (b : basic xs v) (a : checks xs c noneSeen v) :
    Small v xs ∧ ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → c i j = score v xs i j := by
  suffices h : Small v xs by
    have k := (counterLaw h b.dual).mpr ⟨h,fun _ _ _ => rfl⟩
    exact ⟨h,fun i p j q d => a.unique k p q d id⟩
  apply b.small
  suffices f : ∀ r, checks xs c r v → ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ¬r i j → time v i j < v.length from
    fun i p j q d => f _ a i p j q d id
  clear b a
  induction v
  · intro r e i p j q d n
    exact absurd (e i p j q d) n
  rename_i u w ih
  intro r k i p j q d e
  rw [time,List.length_cons]
  split
  · exact Nat.zero_lt_succ _
  rename_i h
  exact Nat.succ_lt_succ (ih _ k.2 i p j q d (fun t => t.elim e h))

end Pinwheel.Collective.Cancel
