import Pinwheel.Collective.FlowOverrides
import Pinwheel.Collective.FlowParity

/-! One test for every nonempty subset really can be necessary if
selections are anchored or empty. This does not constrain other codes. -/
namespace Pinwheel.Collective.Flow.Polarity

open Duplex Colors

variable {n : Nat} {k z : SetOf n} {a b : Bool}

def emptySet (n : Nat) : SetOf n := fun _ => false

def edge (z : SetOf n) (a : Bool) (w : List (Selection n)) :=
  ∃ i, z i = true ∧ execute z a w = execute (Question.flip i z) a w

variable {i : Fin n} {w : List (Selection n)}

theorem bit_present (e : z ≠ emptySet n) : ∃ i, z i = true := by
  apply Classical.byContradiction
  intro k
  exact e (funext fun i => Bool.eq_false_iff.mpr fun h => k ⟨i,h⟩)

theorem miss_remains (p : z i = true) (m : outside z k = true) :
    outside (Question.flip i z) k = true := by
  obtain ⟨j,h,q⟩ := catches.mp m
  exact catches.mpr ⟨j,by simp [Question.flip,show i ≠ j from by grind,h],q⟩

theorem another_hit (e : z ≠ k) (m : outside z k = false) :
    ∃ i, z i = true ∧ outside (Question.flip i z) k = false := by
  have miss : ¬More z k := fun h => by have := catches.mpr h; grind
  have zne : ∃ i, z i ≠ k i := Classical.byContradiction fun h =>
    e (funext fun i => Classical.byContradiction fun q => h ⟨i,q⟩)
  obtain ⟨i,h⟩ := zne
  unfold More at miss
  refine ⟨i,by grind,?_⟩
  apply Bool.eq_false_iff.mpr
  rintro t
  obtain ⟨j,a,b⟩ := catches.mp t
  unfold Question.flip at a
  grind

theorem last_rule (ne : z ≠ emptySet n) (e : some z ∉ w.reverse) : edge z a w.reverse := by
  induction w
  · obtain ⟨i,h⟩ := bit_present ne; exact ⟨i,h,rfl⟩
  rename_i u w ih
  rw [List.reverse_cons] at e ⊢
  simp only [List.mem_append,List.mem_singleton,not_or] at e
  obtain ⟨i,h,t⟩ := ih e.1
  rcases u with _|k
  · exact ⟨i,h,by rw [append,append,t]; rfl⟩
  cases m : outside z k
  · obtain ⟨j,u,r⟩ := another_hit (by grind) m
    exact ⟨j,u,by simp only [append]; simp [execute,stepRef,m,r]⟩
  refine ⟨i,h,?_⟩
  rw [append,append,t]
  simp [execute,stepRef,m,miss_remains h m]

theorem forced (h : ∀ z, execute z a w = Question.parity (List.finRange n) z)
    (ne : z ≠ emptySet n) : some z ∈ w := by
  apply Classical.byContradiction
  intro k
  have e := last_rule (w:=w.reverse) (a:=a) ne (by simpa using k)
  rw [List.reverse_reverse] at e
  obtain ⟨i,_,p⟩ := e
  rw [h,h,Question.inside (List.nodup_finRange n) (List.mem_finRange i)] at p
  simp at p

theorem required (h : ∀ z, execute z a w = Question.parity (List.finRange n) z) :
    2^n ≤ (w.filter Option.isSome).length+1 := by
  let l := (rows n).map some
  have d : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (order n).imp
    rintro x y ⟨i,p,q⟩
    grind
  have t : l ⊆ some (emptySet n) :: w.filter Option.isSome := by
    intro j m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    by_cases k : y = emptySet n
    · simp [k]
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨forced h k,rfl⟩)
  simpa [l,Colors.size] using d.length_le_of_subset t

end Pinwheel.Collective.Flow.Polarity
