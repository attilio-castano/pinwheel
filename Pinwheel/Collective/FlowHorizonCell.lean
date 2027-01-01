import Pinwheel.Collective.FlowHorizonEntry

/-! The two receiver programs. The final slot suppresses late offers and
clears B holds. Both kinds of listener end at a direct register boundary. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex

variable {i j k : Nat} {x : Pair} {xs : List Pair} {d : Bool} {s : Hold}

def sample (d : Bool) (p : Pair) := if d then p.right else p.left

def listen (d : Bool) (j k : Nat) : Pair :=
  if d then ⟨decide (j < k),j == k⟩ else ⟨j == k,false⟩

def active (f : Pair) (more : Bool) : Pair := ⟨f.left,f.right && more⟩

def retain (more : Bool) : Pair := ⟨true,more⟩

def cell (d : Bool) (j : Nat) : Nat → Hold → List Pair → Hold
  | _, s, [] => s
  | k, s, f::fs =>
    cell d j (k+1) (advance s (active f (!fs.isEmpty)) (retain (!fs.isEmpty)) (listen d j k)) fs

def held (b : Bool) : Hold := if b then .early else .ready

theorem sticky : cell d j k .early xs = .early := by
  induction xs generalizing k
  · rfl
  rename_i x xs ih
  rw [cell]
  simp [advance,retain,ih]

theorem drain (xs : List Pair) : cell d j k .late (x::xs) = .ready := by
  induction xs generalizing k x
  · simp [cell,advance,active,retain]
  rename_i y ys ih
  rw [cell]
  simp [advance,retain,ih]

theorem remain (h : j < k) : cell d j k .ready xs = held (d && anyA xs) := by
  induction xs generalizing k
  · simp [cell,held,anyA]
  rename_i x xs ih
  rw [cell]
  have l : listen d j k = ⟨d,false⟩ := by
    cases d <;> simp [listen,h,Nat.ne_of_lt h]
  rw [l]
  have v := ih (show j < k+1 by omega)
  unfold anyA at *
  cases d <;> cases a : x.left <;> simp [advance,active,a,sticky,v,held]

theorem wait_for (h : k < j) :
    cell d j k .ready (x::xs) = cell d j (k+1) .ready xs := by
  have e : listen d j k = empty := by
    cases d <;> simp [listen,empty,Nat.ne_of_gt h,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  simp [cell,e,advance,empty]

theorem mark :
    cell false j j .ready (x::xs) = held x.left := by
  rw [cell]
  cases h : x.left <;> simp [advance,active,listen,h,sticky,remain (show j < j+1 by omega),held]

theorem data :
    cell true j j .ready (x::xs) = held (!x.right && anyA xs) := by
  rw [cell]
  cases xs
  · simp [advance,active,listen,cell,held,anyA]
  cases h : x.right <;> simp [advance,active,listen,h,drain,remain (show j < j+1 by omega),held]

theorem record :
    cell d (k+i) k .ready xs = held (sample d (entry (snapshot xs) i)) := by
  induction xs generalizing i k
  · cases d <;> simp [cell,entry,snapshot,empty,held,sample]
  rename_i x xs ih
  cases i
  · rw [Nat.add_zero,here]
    cases d
    · exact mark
    exact data
  rename_i i
  rw [wait_for (by omega),later,show k+(i+1) = k+1+i by omega,ih]

end Pinwheel.Collective.Flow.Horizon
