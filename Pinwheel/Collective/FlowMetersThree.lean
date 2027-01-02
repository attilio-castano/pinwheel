import Pinwheel.Collective.FlowMetersSave

/-! The third mask removes the entire passive bank when only the predicate matters. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {n : Nat}

inductive Reading where
  | a | b | both
  deriving DecidableEq

def measure : Reading → Pair
  | .a => yesA
  | .b => yesB
  | .both => full

def triple (n : Nat) : List (Test ι Reading) :=
  List.replicate n ⟨measure,fun _ => empty⟩

def xorCount (w : List Pair) := w.countP (fun x => x.left != x.right)

def balance (l : List (Test ι Reading)) (w : List Pair) :=
  observe .a l w + observe .b l w - 2*observe .both l w

omit ι in
theorem exact_count : xorCount w = w.length ↔ alone w := by
  simp [xorCount,List.countP_eq_length,alone,exclusive]

theorem overlap (e : w.length = n) :
    let l := triple (ι:=ι) n
    observe .a l w + observe .b l w = xorCount w + 2*observe .both l w := by
  subst n
  induction w
  · rfl
  rename_i f w ih
  rcases f with ⟨x,y⟩
  simp only [triple,xorCount,List.length_cons,List.replicate_succ,List.countP_cons,observe] at *
  cases x <;> cases y <;> simp [measure,meets,yesA,yesB,full] <;> omega

theorem counts (e : w.length = n) : balance (triple (ι:=ι) n) w = xorCount w := by
  have x := overlap (ι:=ι) e
  simp only at x
  rw [balance,x,Nat.add_sub_cancel]

theorem three (n : Nat) : Solves g p (triple n) := by
  intro w v e f y _ t
  simp [triple] at e f
  apply exact_count.mp
  rw [←counts (ι:=ι) f,balance]
  rw [←y .a,←y .b,←y .both]
  exact (counts (ι:=ι) e).trans ((exact_count.mpr t).trans (e.trans f.symm))

end Pinwheel.Collective.Flow.Counters
