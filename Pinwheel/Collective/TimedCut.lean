import Pinwheel.Collective.TimedPlan

/-! One fixed right endpoint per input. At a reached date, all
using later endpoints can be removed and all earlier ones enabled. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

def Covers (word more : Line) := ∀ v, word v → more v

def Ends (g : Group) (finish : Nat → Nat) := ∀ v ∈ g, v.hi = finish v.owner

def initial (finish : Nat → Nat) (n : Nat) (i : Nat) := finish i ≤ n

def trim (word : Line) (finish : Nat → Nat) (n : Nat) (i : Nat) :=
  word i ∧ initial finish n i

variable {more : Line} {finish : Nat → Nat}

theorem Pass.grow (x : Pass word g s j) (y : Pass more g u i)
    (sub : Covers word more) (start : s ≤ u) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  apply x.blocked i (Nat.le_trans start y.up) lt
  exact fun v mem on => y.clear v mem (sub _ on)

theorem Runs.grow (x : Runs word a s j) (y : Runs more a u i)
    (sub : Covers word more) (start : s ≤ u) : j ≤ i := by
  induction x generalizing u i
  · rename_i pass
    cases y
    exact pass.grow (by assumption) sub start
  rename_i pass _ ih
  cases y
  exact ih (by assumption) (pass.grow (by assumption) sub start)

theorem Ends.pair (ok : Ends (g++h) finish) : Ends g finish ∧ Ends h finish := by
  exact ⟨fun _ mem => ok _ (List.mem_append_left _ mem),
    fun _ mem => ok _ (List.mem_append_right _ mem)⟩

theorem Pass.trimmed (x : Pass word g s j)
    (ok : Ends g finish) (cap : j ≤ n) : Pass (trim word finish n) g s j := by
  refine ⟨x.up,fun v mem on => x.clear v mem on.1,?_⟩
  intro i lo hi clear
  apply x.blocked i lo hi
  intro v mem on
  by_cases stop : finish v.owner ≤ n
  · exact clear v mem ⟨on,stop⟩
  have := ok v mem
  have := x.clear v mem on
  omega

theorem Runs.trimmed (x : Runs word a s j)
    (ok : Ends a.sends finish) (cap : j ≤ n) : Runs (trim word finish n) a s j := by
  induction x
  · rename_i pass
    exact .one (pass.trimmed ok cap)
  rename_i pass run ih
  obtain ⟨l,r⟩ := Ends.pair ok
  exact .next (pass.trimmed l (Nat.le_trans run.up cap)) (ih r cap)

end Pinwheel.Collective.Timed
