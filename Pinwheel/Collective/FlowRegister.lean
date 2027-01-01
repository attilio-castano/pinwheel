import Pinwheel.Collective.FlowBatch

/-! Split a table horizontally by its row address and vertically by its column.
A site for output i and column y only knows the bits f(x,y)[i] over rows x. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]

abbrev Bits (I J : Type) := I ⊕ J → Bool

inductive Site (I J : Type)
  | bit (i : I ⊕ J)
  | inv (i : I ⊕ J)
  | row (x : I → Bool)
  | cell (i : I ⊕ J) (y : J → Bool)

def stored (x : Bits I J) : Pool (Site I J)
  | .bit i => if x i then .ready else .early
  | _ => .ready

def mismatches (b : Bool) (i : I ⊕ J) : Site I J → Bool
  | .bit _ => false
  | .inv j => b && decide (i = j)
  | .row x => i.elim (fun k => x k != b) (fun _ => false)
  | .cell _ y => i.elim (fun _ => false) (fun k => y k != b)

def test (b : Bool) (i : I ⊕ J) : Vote (Site I J) :=
  ⟨fun p => match p with
    | .bit j => b && decide (i = j)
    | .inv j => !b && decide (i = j)
    | _ => false, mismatches b i⟩

def entries (is : List I) (f : Bits I J → Bits I J) (x : I → Bool) : Vote (Site I J) :=
  ⟨fun p => match p with
    | .row z => is.all (fun i => x i == z i)
    | _ => false,
   fun p => match p with
    | .cell i y => f (Sum.elim x y) i
    | _ => false⟩

def storeBit (i : I ⊕ J) : Vote (Site I J) :=
  ⟨fun p => match p with
    | .cell j _ => decide (i = j)
    | _ => false,
   fun p => match p with
    | .bit j => decide (i = j)
    | _ => false⟩

def decode (bits : List (I ⊕ J)) :=
  batch true false (bits.map (test true)) ++ batch true false (bits.map (test false))

def lookup (is : List I) (rs : List (I → Bool)) (f : Bits I J → Bits I J) :=
  batch true false (rs.map (entries is f))

def writeBack (bits : List (I ⊕ J)) := [rest wipe] ++ commit (bits.map storeBit)

def table (is : List I) (bits : List (I ⊕ J)) (rs : List (I → Bool)) (f : Bits I J → Bits I J) :=
  decode bits ++ lookup is rs f ++ writeBack bits

variable {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}

theorem register_valid : Valid (table is bits rs f) := by
  simp only [table,decode,lookup,writeBack,valid_append,valid_batch,valid_commit,true_and,and_true]
  rw [valid_cons]
  exact ⟨.inr (by simp [rest]),by simp [Valid]⟩

theorem register_size (h : 0 < bits.length) :
    (table is bits rs f).length = 3*bits.length + rs.length + 1 := by
  simp [table,decode,lookup,writeBack,batch,length_commit]
  omega

theorem apart_test (b : Bool) : Apart (test (I:=I) (J:=J) b) := by
  intro _ _ j
  cases b <;> cases j <;> simp [test,mismatches]

theorem apart_bits : Apart (storeBit (I:=I) (J:=J)) := by
  intro _ _ j
  cases j <;> simp [storeBit]

omit [DecidableEq I] [DecidableEq J] in
theorem apart_entries : Apart (entries is f) := by
  intro _ _ j
  cases j <;> simp [entries]

end Pinwheel.Collective.Flow
