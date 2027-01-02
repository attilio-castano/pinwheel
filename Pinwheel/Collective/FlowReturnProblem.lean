import Pinwheel.Collective.FlowReturnSearch

/-! The six jobs and the directory, independent of every chip, clock
and layout. The same source applies to private and public directories.
An edit changes one request bit and moves both selected addresses. -/
namespace Pinwheel.Collective.Flow.Return.Edit

open Line

def left (i j : Nat) := (j == 2 && i == 4) || (j == 4 && i == 5)
def right (i j : Nat) := i == j+1

def vacant (a b : Nat) := Parallel.vacant 6 left right a.testBit b.testBit
def firstJob (a b : Nat) := Search.job 6 left right a.testBit b.testBit

def rows := [3,0,6,7,4,2,0]

def assigned (a b : Nat) (table : List Nat) :=
  Search.bookAt table (firstJob a b)

def answer (a b : Nat) (table : List Nat) (mask : Nat) :=
  mask.testBit (assigned a b table)

/-- Precompute one bit per possible job without seeing either provider. -/
def direct (table : List Nat) (mask : Nat) :=
  table.map (fun row => mask.testBit (Search.crew row))

variable {a b mask i j : Nat} {table : List Nat}

theorem found : firstJob a b ≤ 6 ∧ Least (vacant a b) (firstJob a b) := by
  exact Search.vacancy

theorem precompute (bound : firstJob a b < table.length) :
    (direct table mask)[firstJob a b]? = some (answer a b table mask) := by
  simp [direct,List.getElem?_map,List.getElem?_eq_getElem bound,answer,assigned,Search.bookAt]

theorem forwards (seven : table.length = 7) :
    assigned a b table < 4 ∧ Least (ask (vacant a b) Six.crews (table.map Six.names))
      (assigned a b table) := by
  apply Search.selected _ found.2
  rw [seven]
  exact Nat.lt_succ_of_le found.1

def outcome (a b mask : Nat) (table := rows) :=
  (firstJob a b, assigned a b table, answer a b table mask)

example : outcome 0b110001 0b111110 0b0010 = (2,1,true) := by
  decide +kernel

example : outcome 0b110101 0b111110 0b0010 = (4,2,false) := by
  decide +kernel

example : outcome 63 63 8 = (6,3,true) := by
  decide +kernel

end Pinwheel.Collective.Flow.Return.Edit
