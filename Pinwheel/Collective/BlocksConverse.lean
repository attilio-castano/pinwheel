import Pinwheel.Collective.BlocksTest

/-! When there is no shared tick, a short series can push the next test out of the block. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}
variable {x y z : List Bool} {F G : Nat → Nat → Nat}
variable {S : List Bool → Prop} {us vs : List (List Bool)}

theorem absent (bad : ¬ Common p S) (h : q < p) :
    ∃ u, S u ∧ u[q]? ≠ some true := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨q,h,fun u has => ?_⟩
  apply Classical.byContradiction
  intro no
  exact none ⟨u,has,no⟩

theorem witness (size : Metered p S) (pos : 0 < d) (bad : ¬ Common p S)
    (lo : q < p) (left : p ≤ q+n) :
    ∃ us, us.length ≤ n ∧ (∀ w ∈ us, S w) ∧ hits (p*d) q (series p d us) < us.length := by
  induction n generalizing q
  · omega
  rename_i n ih
  obtain ⟨u,yes,no⟩ := absent bad lo
  by_cases next : ∃ j, q ≤ j ∧ u[j]? = some true
  · obtain ⟨j,low,hit⟩ := next
    obtain ⟨i,_,first⟩ := earliest hit low
    have more : q < i := Nat.lt_of_le_of_ne first.1 (fun eq => no (eq.symm ▸ first.2.1))
    have hi := first.inside
    rw [size u yes] at hi
    obtain ⟨tail,len,family,fail⟩ := ih hi (by omega)
    refine ⟨u::tail,by simp [len],?_,?_⟩
    · simpa using And.intro yes family
    obtain ⟨one,step⟩ := first.tested (size u yes) pos
    rw [show series p d (u::tail) = test p d u ++ series p d tail from rfl,
      hits_append,one,step,List.length_cons]
    omega
  have blank := (quiet (p*d) (w := u) (q := q) (fun t lb _ tick => next ⟨t,lb,tick⟩)).1
  exact ⟨[u],by simp,by simpa,by simp [series,test,hits_append,blank]⟩

theorem exactTest (width : 0 < p) (pos : 0 < d) (size : Metered p S) :
    Pass p d p S ↔ Common p S := by
  refine ⟨?_,fun yes => yes.count size pos p⟩
  intro ok
  apply Classical.byContradiction
  intro no
  obtain ⟨us,len,all,fail⟩ := witness size pos no width (n := p) (by omega)
  rw [ok us len all] at fail
  omega

end Pinwheel.Collective.Blocks
