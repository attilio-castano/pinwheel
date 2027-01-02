import Pinwheel.Collective.AdmitGreedy
import Pinwheel.Collective.FlowLeast

/-! The same questions under two implementations. A job is free when
both providers leave it open. Its index selects the crew predicates.
The last crew stands for an unfilled request. -/
namespace Pinwheel.Collective.Flow.Return

open Admit Line

namespace Parallel

def vacant (n : Nat) (e f : Graph) (x y : Request) (j : Nat) :=
  j ∉ greedy e x n ∧ j ∉ greedy f y n

end Parallel

/-- Priority order is the order of g. A final always-eligible crew can close the list. -/
def eligible (g : List Nat) (x : Nat → Bool) (j : Nat) :=
  ∃ i ∈ g, x i = true ∧ g.idxOf i = j

/-- A table after P. The first true row of P supplies the requested set. -/
def ask (P : Nat → Prop) (g : List Nat) (table : List (Nat → Bool)) (j : Nat) :=
  ∃ k x, Least P k ∧ table[k]? = some x ∧ eligible g x j

namespace Six

def crews := [0,1,2,3]
def names (n : Nat) : Nat → Bool := fun i => i == 3 || n.testBit i

end Six

end Pinwheel.Collective.Flow.Return
