import Pinwheel.Collective.FlowRegister

/-! Two parallel comparisons per input bit. After them exactly the matching row
and a column per output remain active, even for an empty half-address. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}
  {j : Site I J} {i : I ⊕ J} {r : I → Bool} {c : J → Bool}

def highPass (g : List (Site I J)) (bits : List (I ⊕ J)) (x : Bits I J) :=
  finish g (stored x) (batch true false (bits.map (test true)))

def decoded (g : List (Site I J)) (bits : List (I ⊕ J)) (x : Bits I J) :=
  finish g (stored x) (decode bits)

def Matches (x : Bits I J) (p : Site I J) :=
  ∀ i, mismatches (x i) i p = false

theorem probes {p : Pool (Site I J)} (b : Bool) :
    reaches p (test b) j ↔ ∃ i, p (if b then .bit i else .inv i) = .ready ∧
      mismatches b i j = true := by
  constructor
  · rintro ⟨i,k,w,m,d⟩
    refine ⟨i,?_,d⟩
    cases b <;> cases k <;> simp [test] at * <;> grind
  rintro ⟨i,p,q⟩
  refine ⟨i,_,p,?_,q⟩
  cases b <;> simp [test]

theorem complements (h : Covers g) (k : Covers bits) :
    highPass g bits x (.inv i) = .ready ↔ x i = false := by
  rw [highPass,changed_iff h k (apart_test _),probes]
  simp [stored,mismatches]

theorem survivor (h : Covers g) (k : Covers bits) :
    decoded g bits x j = .ready ↔ stored x j = .ready ∧ Matches x j := by
  rw [decoded,decode,finish_append,←highPass]
  rw [changed_iff h k (apart_test _),probes]
  simp only [Bool.false_eq_true,if_false,complements h k]
  rw [highPass,changed_iff h k (apart_test _),probes]
  simp only [if_true,stored]
  unfold Matches
  grind

theorem chosen_row (h : Covers g) (k : Covers bits) :
    decoded g bits x (.row r) = .ready ↔ r = fun i => x (.inl i) := by
  rw [survivor h k]
  constructor
  · intro z
    funext i
    simpa [mismatches] using z.2 (.inl i)
  rintro rfl
  refine ⟨rfl,?_⟩
  rintro (i|j) <;> simp [mismatches]

theorem chosen_column (h : Covers g) (k : Covers bits) :
    decoded g bits x (.cell i c) = .ready ↔ c = fun j => x (.inr j) := by
  rw [survivor h k]
  constructor
  · intro z
    funext l
    simpa [mismatches] using z.2 (.inr l)
  rintro rfl
  refine ⟨rfl,?_⟩
  rintro (a|j) <;> simp [mismatches]

theorem untouched : decoded g bits x (.bit i) = stored x (.bit i) := by
  rw [decoded,decode,finish_append,matrix (apart_test false).independent,
      matrix (apart_test true).independent]
  have q (s : Pool (Site I J)) (b : Bool) : hit g s (bits.map (test b)) (.bit i) = false := by
    simp [hit,test,mismatches]
  simp [q,effect]

end Pinwheel.Collective.Flow
