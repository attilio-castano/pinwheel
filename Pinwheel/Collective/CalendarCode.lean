import Pinwheel.Collective.ChoiceSequence
import Pinwheel.Collective.DrainKey

/-! Aggregate a bitmap without exporting it. The program remembers
the previous bit in the phase of E. One guarded stream charges
for ones and starts, the other charges for starts alone. -/
namespace Pinwheel.Collective.Feedback.Calendar

open Choice
open Weight (charge charge_append)
open Drain (Row)

def mark (b : Bool) : Row := if b then 14 else 0

def state (b : Bool) := Index.entry (mark b).val

def word (b : Bool) := digits 9 (if b then 106 else 10)

def edge (p b : Bool) := (!p && b).toNat

def runs : Bool → List Bool → Nat
  | _, [] => 0
  | p, b::xs => edge p b + runs b xs

def last : Bool → List Bool → Bool
  | p, [] => p
  | _, b::xs => last b xs

def data (xs : List Bool) := xs.flatMap word

def packet (xs : List Bool) := header ++ data xs

def left (xs : List Bool) := 1 + xs.count true + runs false xs - (last false xs).toNat

def right (xs : List Bool) := 1 + runs false xs

variable (p : Bool) (xs : List Bool)

theorem one : ∀ a b,
    run (state a) (word b) = state b ∧
    charge false (state a) (word b) + a.toNat + edge a b = 6 ∧
    charge true (state a) (word b) + edge a b = 3 := by
  decide +kernel

theorem size : (data xs).length = 9*xs.length := by
  induction xs
  · rfl
  rename_i x xs ih
  simp only [data,List.flatMap_cons,List.length_append,word,digits,List.length_map,
    List.length_range,List.length_cons] at ih ⊢
  omega

theorem length : (packet xs).length = 4+9*xs.length := by
  rw [packet,List.length_append,size]
  rfl

theorem path :
    run (state p) (data xs) = state (last p xs) ∧
    charge false (state p) (data xs) + p.toNat + xs.count true + runs p xs =
      6*xs.length + (last p xs).toNat ∧
    charge true (state p) (data xs) + runs p xs = 3*xs.length := by
  induction xs generalizing p
  · simp [data,run,runs,last,charge]
  rename_i b xs ih
  obtain ⟨toB,c,e⟩ := one p b
  obtain ⟨target,tc,te⟩ := ih b
  change run (state p) (word b ++ data xs) = _ ∧
    charge false (state p) (word b ++ data xs) + _ + _ + _ = _ ∧
    charge true (state p) (word b ++ data xs) + _ = _
  rw [Feedback.append,charge_append,charge_append,toB,last,runs,List.length_cons,target]
  cases b <;> simp at * <;> omega

theorem bounds :
    runs p xs ≤ xs.count true ∧
    xs.count true + runs p xs + p.toNat ≤ xs.length + (last p xs).toNat ∧
    (last p xs).toNat ≤ p.toNat + runs p xs ∧
    (0 < xs.count true → 0 < p.toNat + runs p xs) := by
  induction xs generalizing p
  · simp [runs,last]
  rename_i b xs ih
  specialize ih b
  cases p <;> cases b <;> simp [runs,last,edge] at *
  all_goals grind

theorem accounting :
    run first (packet xs) = state (last false xs) ∧
    1 ≤ left xs ∧ 1 ≤ right xs ∧
    charge false first (packet xs) + left xs = 3+6*xs.length ∧
    charge true first (packet xs) + right xs = 3+3*xs.length := by
  rw [packet,Feedback.append,charge_append,charge_append,launched]
  have a : charge false first header = 2 := rfl
  have b : charge true first header = 2 := rfl
  rw [a,b,show phase 0 = state false from rfl]
  obtain ⟨out,c,e⟩ := path false xs
  have h := bounds false xs
  simp only [Bool.toNat_false, Nat.zero_add] at h c
  unfold left right
  exact ⟨out,by omega⟩

theorem fit :
    1 + (packet xs).length ≤ 65535 ↔ xs.length ≤ 7281 := by
  rw [length]
  omega

theorem ready (le : xs.length ≤ 7281) :
    3+6*xs.length ≤ 65535 ∧ 3+3*xs.length ≤ 65535 := by
  omega

variable {α : Type} (oneOwner : α) (others : List α) (tests : List (α → Bool))

def question (test : α → Bool) : Question α :=
  ⟨word false, word true, by unfold Below; decide +kernel, test⟩

def joint := tests.map fun a => a oneOwner && others.all a
def send (i : α) := packet (tests.map (· i))
def wire := Question.combine oneOwner others (send tests)

theorem emit (f : Question α → Bool) :
    Question.emit (tests.map question) f = data (tests.map (fun a => f (question a))) := by
  have wordEq (q : α → Bool) : (question q).pick (f (question q)) = word (f (question q)) := by
    cases f (question q) <;> rfl
  simp [Question.emit,data,List.flatMap_map,wordEq]

theorem meet : wire oneOwner others tests = packet (joint oneOwner others tests) := by
  have sender : send tests =
      fun i => header ++ Question.send (tests.map question) i ++ [] := by
    funext i
    simp only [Question.send,emit,send,packet,question,List.append_nil]
  rw [wire,sender,Question.frame,Question.unanimous,emit,List.append_nil]
  rfl

theorem joint_length : (joint oneOwner others tests).length = tests.length := by
  simp [joint]

theorem size_wire : (wire oneOwner others tests).length = 4+9*tests.length := by
  rw [meet,length,joint_length]

theorem size_send (i : α) : (send tests i).length = 4+9*tests.length := by
  rw [send,length,List.length_map]

end Pinwheel.Collective.Feedback.Calendar
