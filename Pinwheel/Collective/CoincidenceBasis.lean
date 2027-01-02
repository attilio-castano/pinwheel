import Pinwheel.Collective.CoincidenceDiagonal

/-! No recoding of the first publisher can compress the complete collection of block equality tests. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Eligible Spans All chunk)
open Layers (cube member)
variable {s d k n p m : Nat} {x y : Label} {ds : List Nat} {fs : List (Label → Bool)}
variable {i j : Token} {is : List Token}

theorem required (v : ∀ i ∈ is, valid n i) (r : is.Pairwise earlier)
    (h : ∀ i ∈ is, Eligible n fs (queryBit i)) :
    is.length ≤ fs.length-1 := by
  let f (i : Token) (t : i ∈ is) := Classical.choose (support (v i t) (h i t))
  have w (i : Token) (t : i ∈ is) : f i t ∈ fs.dropLast ∧ WitnessFor n i (f i t) :=
    Classical.choose_spec (support (v i t) (h i t))
  let chosen := is.pmap f (fun _ t => t)
  have u : chosen ⊆ fs.dropLast := by
    intro q e
    obtain ⟨i,a,rfl⟩ := List.mem_pmap.mp e
    exact (w i a).1
  have good : chosen.Nodup := by
    apply List.pairwise_pmap _ |>.mpr
    apply r.imp
    intro i j e a b g
    have x := (w i a).2
    have y := (w j b).2
    rw [g] at x
    exact incompatible (v i a) (v j b) e (y.2 _ (lengthWord (v _ a)) x.1)
      (x.2 _ (lengthWord (v _ b)) y.1)
  simpa only [chosen,List.length_pmap,List.length_dropLast] using good.length_le_of_subset u

theorem optimalLetters (h : ∀ d ∈ ds, 0 < d)
    (q : ∀ i ∈ tokens 0 ds, Eligible ds.sum fs (queryBit i)) :
    (symbols 0 ds).length ≤ fs.length-1 := by
  have v (i : Token) (t : i ∈ tokens 0 ds) : valid ds.sum i := by
    simpa using (positions h t).2
  rw [numLetters,←population (s:=0)]
  exact required v (ordered h) q

theorem tokenSize (u : List (Label → Bool)) (a : p ≤ 2*m) (e : 1 ≤ k)
    (q : ∀ i ∈ tokens 0 (Rectangle.blocks (2*m) k p), Eligible (k*(2*m)+p) u (queryBit i)) :
    width m k p ≤ u.length-1 := by
  have h : ∀ d ∈ Rectangle.blocks (2*m) k p, 0 < d := by
    intro d t
    rw [Rectangle.blocks,List.mem_append,List.mem_replicate,List.mem_replicate] at t
    omega
  have b := optimalLetters (fs:=u) h (by rw [(Rectangle.pieces a).2]; exact q)
  rw [(sharedBudget a).2] at b
  exact b

end Pinwheel.Collective.Coincidence
