import Pinwheel.Collective.CancelScore

/-! If every pair does at least as well as in an implementable rule, all triple choices coincide. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

theorem earlier (h : Small w xs) (le : covers w v xs) (t : Triple xs x y z)
    (f : first w x y z) (date : time w x y < n) : first v x y z := by
  induction n generalizing x y z
  · omega
  rename_i n ih
  obtain ⟨a,b,c,d,l,r⟩ := t
  suffices picks v x y z = true from ((marked _ _ _ _).mp this).2.2
  refine recover (p:=picks w x y) (q:=picks v x y) (le x a y b d) ?_ z c
    ((marked _ _ _ _).mpr ⟨l,r,f⟩)
  intro i m e
  obtain ⟨p,q,g⟩ := (marked _ _ _ _).mp e
  refine (marked _ _ _ _).mpr ⟨p,q,?_⟩
  have s : Triple xs x y i := ⟨a,b,m,d,p,q⟩
  rcases choice h s with k|k|k
  · exact k
  · have low := k.1
    rw [comm w y x] at low
    exact absurd (ih s.rotate k (by omega)) g.excludes.1
  have low := k.2
  exact absurd (ih s.rotate.rotate k (by omega)) g.excludes.2

theorem decode (h : Small w xs) (le : covers w v xs) : same w v xs := by
  apply sufficesFor.same h
  exact fun _ _ _ t f => earlier h le t f (Nat.lt_succ_self _)

theorem same.scores (p : same w v xs) (a : x ∈ xs) (b : y ∈ xs) (d : x ≠ y) :
    score w xs x y = score v xs x y := by
  apply List.countP_congr
  intro z c
  simp only [marked]
  by_cases hx : x = z
  · simp [hx]
  by_cases hy : y = z
  · simp [hy]
  rw [p x y z ⟨a,b,c,d,hx,hy⟩]

theorem compact (h : Small w xs) (g : Small v xs) :
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → score w xs x y = score v xs x y) ↔
      ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  rw [←interface h g]
  constructor
  · exact fun e => decode h (fun x a y b d => Nat.le_of_eq (e x a y b d))
  exact fun q _ a _ b d => q.scores a b d

end Pinwheel.Collective.Cancel
