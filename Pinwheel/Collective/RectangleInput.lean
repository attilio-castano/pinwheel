import Pinwheel.Collective.RectangleLatency

/-! The coding width constrains every schedule, even with unlimited listeners. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}
variable {g : List Label} {r : Box} {i j : Nat}
open Listen (bits)
open Checkpoint (Test row)
variable {fs : List (Label → Bool)} {f h : Label → Bool} {vs : List Test} {v : Test}

theorem widthTime (s : ∀ l ∈ ls, Wired n fs l) (e : Correct n ls) :
    2^n ≤ (3+6*((fs.length-1)+1))^ls.length := by
  have u : Correct n (ls.map (collapse n (source fs))) :=
    fun x y a b => (readSmall s a b).trans (e x y a b)
  have h : entries (ls.map (collapse n (source fs))) =
      List.replicate ls.length (3+6*((fs.length-1)+1)) := by
    clear s e u
    induction ls <;> simp_all only [entries,List.map_cons,List.map_nil,List.length_cons,
      List.length_nil,List.replicate_succ,List.replicate_zero,collapse,source,List.length_map,
      List.length_dropLast]
  simpa only [h,copies.2] using product u

theorem fixed (v : Eligible n fs f) (a : x.length = n) (b : y.length = n)
    (u : ∀ h ∈ fs.dropLast, h x = h y) : f x = f y := by
  rcases v.union with t|t
  · exact (t x a).trans (t y b).symm
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro p
    obtain ⟨q,r,d,e⟩ := t _ a p
    exact e _ b ((u _ r).symm.trans d)
  intro p
  obtain ⟨q,r,d,e⟩ := t _ b p
  exact e _ a ((u _ r).trans d)

theorem minimumWidth (s : ∀ l ∈ ls, Wired n fs l) (e : Correct n ls) :
    n ≤ fs.length-1 := by
  let q := fs.dropLast.map fun h => Box.mk h (fun _ => true)
  have u : (pattern q n).Nodup := by
    apply uniquePatterns
    intro x z a b h
    apply distinct a b
    intro y c
    rw [←e _ _ a c,←e _ _ b c]
    apply indistinct
    intro r v
    obtain ⟨l,m,t⟩ := List.mem_flatten.mp v
    apply fixed (s _ m _ t) a b
    intro p w
    exact List.map_eq_map_iff.mp h _ (List.mem_map_of_mem w)
  have t : pattern q n ⊆ cube (fs.length-1) := by
    intro y p
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
    exact member.mpr (by simp [signature,q])
  have v := u.length_le_of_subset t
  rw [pattern,List.length_map,card,card] at v
  exact Nat.le_of_not_lt fun w => Nat.not_lt.mpr v (Nat.pow_lt_pow_right (by decide) w)

end Pinwheel.Collective.Rectangle
