import Pinwheel.Collective.FlowLookup

/-! Writing a bit needs only the ready cells for that bit. An old A hold
survives. Whether we first release A determines which algebra we compile. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}
  {j : Site I J} {i : I ⊕ J} {r : I → Bool} {c : J → Bool}
  {p : Pool (Site I J)} {z y : Bits I J}

def reads (p : Pool (Site I J)) (y : Bits I J) :=
  ∀ i, (∃ c, p (.cell i c) = .ready) ↔ y i = false

def retains (p : Pool (Site I J)) (z : Bits I J) :=
  ∀ j, p j = .early ↔ stored z j = .early

def meet (z y : Bits I J) : Bits I J := fun i => z i && y i

theorem write_iff (h : reads p y) : reaches p storeBit (.bit i) ↔ y i = false := by
  rw [←h]
  constructor
  · rintro ⟨j,q,w,b,d⟩
    cases q <;> simp [storeBit] at b d <;> grind
  rintro ⟨v,a⟩
  exact ⟨i,.cell i v,a,by simp [storeBit],by simp [storeBit]⟩

theorem load_result (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    reads (result g is bits rs f x) (f x) := by
  intro i
  simp [result_cell h k a b]

theorem load_prepared (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    reads (prepared g is bits rs f x) (f x) := by
  intro i
  simp [prepared_cell h k a b]

theorem remembered : retains (result g is bits rs f x) x := by
  intro j
  rw [result,lookup,matrix apart_entries.independent,decoded,decode,finish_append,
      matrix (apart_test false).independent,matrix (apart_test true).independent]
  simp only [stays]

theorem cleared : retains (prepared g is bits rs f x) (fun _ => true) := by
  intro j
  cases j <;> simp [clean,stored]

theorem result_bit : result g is bits rs f x (.bit i) = stored x (.bit i) := by
  rw [result,lookup,matrix apart_entries.independent,untouched]
  have y : hit g (decoded g bits x) (rs.map (entries is f)) (.bit i) = false := by
    simp [hit,entries]
  simp [y,effect]

theorem written (h : Covers g) (k : Covers bits) (u : reads p y) (v : retains p z)
    (t : ∀ i, p (.bit i) = stored z (.bit i)) :
    finish g p (commit (bits.map storeBit)) = stored (meet z y) := by
  rw [commit_step]
  funext j
  rw [step_flush,matrix apart_bits.independent]
  cases j
  · rename_i i
    have r : hit g p (bits.map storeBit) (.bit i) = !y i := by
      rw [Bool.eq_iff_iff,reached h k,write_iff u,Bool.not_eq_true']
    rw [r,t]
    cases a : z i <;> cases b : y i <;> simp [stored,meet,a,b,effect,mark,free]
  all_goals unfold retains at v
  all_goals simp [hit,storeBit,effect,v,stored]

end Pinwheel.Collective.Flow
