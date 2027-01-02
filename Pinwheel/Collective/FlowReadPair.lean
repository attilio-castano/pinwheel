import Pinwheel.Collective.FlowReadLimit
import Pinwheel.Collective.FlowPhaseSession

/-! One fresh site. Three slots. The final two ordinary bits represent
all four continuable timing classes. No permanent speaker is needed. -/
namespace Pinwheel.Collective.Flow.Readout.PairCode

open Duplex

variable {s r : Phase} {t : Nat}

def pair := [false,true]

def start (s : Phase) : States Bool := fun i => if i then .live else s

def first : Action Bool :=
  ⟨fun i => if i then .left else .right,fun i => ⟨false,i⟩,⟨true,false⟩⟩

def exchange : Action Bool :=
  ⟨fun i => if i then .right else .left,fun _ => ⟨true,false⟩,empty⟩

def applyBit : Action Bool :=
  ⟨fun i => if i then .silent else .left,fun i => ⟨i,false⟩,⟨true,false⟩⟩

def code := [first,exchange,applyBit]

def bits (s : Phase) (i : Bool) :=
  if i then s == .live || s == .a5 else s == .a4 || s == .a5

theorem reads : output pair code (start s) = Screen.enroll (bits s) := by
  funext i
  cases s <;> cases i <;> rfl

theorem all : bits s = bits r ↔ reduce s = reduce r := by
  have e : bits s = bits r ↔ bits s false = bits r false ∧ bits s true = bits r true := by
    refine ⟨fun h => by simp [h],fun ⟨a,b⟩ => funext (fun i => ?_)⟩
    cases i <;> assumption
  rw [e]
  cases s <;> cases r <;> decide +kernel

theorem full (x : Bool → Bool) : ∃ s, bits s = x := by
  refine ⟨if x false then (if x true then .a5 else .a4) else (if x true then .live else .b6),?_⟩
  funext i
  cases a : x false <;> cases b : x true <;> cases i <;> simp [bits,a,b]

theorem fastest (w : List (Action Bool)) (h : ∀ s, output pair w (start s) = Screen.enroll (bits s)) :
    3 ≤ w.length := by
  have m (s : Phase) : Direct (Capture.arrive pair (start s) w) := by
    intro i
    change output pair w (start s) i ≠ _
    rw [h]
    cases e : bits s i <;> simp [Screen.enroll,Screen.showAt,Screen.nobody,e]
  apply minimum (i:=false) (r:=start .b6) _ (m .a4) (m .a5)
  · rw [h,h]; exact fun e => by have := congrFun e true; contradiction
  · rw [h,h]; exact fun e => by have := congrFun e false; contradiction
  exact ⟨rfl,rfl,rfl,fun i k => by cases i <;> first | contradiction | exact ⟨rfl,rfl⟩⟩

end Pinwheel.Collective.Flow.Readout.PairCode
