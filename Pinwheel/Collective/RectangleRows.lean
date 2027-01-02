import Pinwheel.Collective.RectangleTotal
import Pinwheel.Collective.LayersSperner

/-! Every first label needs its own participation pattern, even with overlapping offers. -/
namespace Pinwheel.Collective.Rectangle

open Layers (cube member unique)
variable {n m k p : Nat} {x y z : Label} {ls : List (List Box)} {l : List Box}

def signature (l : List Box) (x : Label) := l.map fun r => r.a x

def pattern (l : List Box) (n : Nat) := (cube n).map (signature l)

theorem card : (cube n).length = 2^n := by
  induction n
  · rfl
  rename_i n ih
  simp only [cube,Layers.double,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem distinct (a : x.length = n) (b : z.length = n)
    (e : ∀ y : Label, y.length = n → dot x y = dot z y) : x = z := by
  induction n generalizing x z
  · simp_all
  rename_i n ih
  cases x
  · simp at a
  cases z
  · simp at b
  rename_i i x j z
  have h (y : Label) (l : y.length = n) : dot x y = dot z y := by
    simpa [dot] using e (false::y) (congrArg Nat.succ l)
  have v := ih (Nat.succ.inj a) (Nat.succ.inj b) h
  subst z
  have d := e (true::x) a
  simp [dot] at d
  rw [d]

theorem indistinct (q : ∀ r ∈ ls.flatten, r.a x = r.a z) : read ls x y = read ls z y := by
  induction ls
  · rfl
  rename_i l ls ih
  rw [List.flatten_cons] at q
  have b : active l x y = active l z y := by
    apply Bool.eq_iff_iff.mpr
    simp only [active,List.any_eq_true,Box.holds,Bool.and_eq_true]
    grind
  rw [read,read,b,ih (fun r h => q r (List.mem_append_right _ h))]

theorem uniquePatterns (h : ∀ x z : Label, x.length = n → z.length = n →
    signature l x = signature l z → x = z) : (pattern l n).Nodup := by
  apply List.pairwise_map.mpr
  apply (unique n).imp_of_mem
  intro x z a b v w
  exact v (h x z (member.mp a) (member.mp b) w)

theorem lengthBound (e : Correct n ls) : n ≤ offers ls := by
  have a : (pattern ls.flatten n).Nodup := by
    apply uniquePatterns
    intro x z a b t
    apply distinct a b
    intro y l
    rw [←e _ _ a l,←e _ _ b l]
    exact indistinct (List.map_eq_map_iff.mp t)
  have s : pattern ls.flatten n ⊆ cube (offers ls) := by
    intro w h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact member.mpr (by rw [signature,List.length_map,List.length_flatten,offers])
  have g := a.length_le_of_subset s
  rw [pattern,List.length_map,card,card] at g
  exact Nat.le_of_not_lt fun t => Nat.not_lt.mpr g (Nat.pow_lt_pow_right (by decide) t)

end Pinwheel.Collective.Rectangle
