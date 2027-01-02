import Pinwheel.Collective.ColorsTrim

/-! Split at a flag that is a miss even for the union of all items.
An appended miss allows the last block to end in a pair. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}

def Safe (k : Nat) (w : Word n) := ∀ x, Returns k (read w x ++ [false])

def Block (k : Nat) (w : Word n) :=
  Safe k w ∧ read w full = on w.length ∧ 0 < turns k w full

def plus (a b : Word n) := a ++ [const false] ++ b

theorem apart (u v : List Bool) (k m : Nat) :
    laps k m (u ++ [false] ++ v) = laps k m u + laps k 0 v := by
  induction u generalizing m
  · rfl
  rename_i h u ih
  cases h <;> simp only [List.cons_append,laps,ih,Nat.add_assoc]

theorem closeLaps (k : Nat) (u : List Bool) :
    laps k 0 (u ++ [false]) = laps k 0 u := by
  have h := apart u [] k 0
  simpa [laps] using h

theorem combined (k : Nat) (a b : Word n) :
    turns k (plus a b) = fun x => turns k a x + turns k b x := by
  funext x
  rw [turns,plus,stopRead,apart]
  rfl

theorem splitSafe (hk : 3 ≤ k) (ok : Safe k (plus a b)) :
    Safe k a ∧ Safe k b := by
  have both (x : SetOf n) : Returns k ((read a x ++ [false]) ++ (read b x ++ [false])) := by
    have h := ok x
    rw [plus,stopRead,List.append_assoc (_ ++ [false])] at h
    exact h
  have start (x) := cut hk (both x)
  exact ⟨start,fun x => (start x).tail (both x)⟩

theorem topLargest (k : Nat) (w : Word n) (x : SetOf n) :
    turns k w x ≤ turns k w full := by
  apply ordered_laps
  induction w
  · exact Feedback.Below.same _
  rename_i h w ih
  have yes : (h.val full && h.val x) = h.val x := by
    have g := h.property x full
    rw [show unite x full = full by funext i; simp [unite,full]] at g
    grind
  exact Feedback.Below.seq (u := [h.val x]) (v := [h.val full])
    ⟨rfl,by simp [Feedback.mask,yes]⟩ ih

theorem blocks (hk : 3 ≤ k) {P : (SetOf n → Nat) → Prop} (base : P (fun _ => 0))
    (each : ∀ w : Word n, Block k w → turns k w empty = 0 → P (turns k w))
    (combine : ∀ f g, P f → P g → P (fun x => f x + g x))
    (ok : Safe k w) (bottom : turns k w empty = 0) : P (turns k w) := by
  generalize h : w.length = m
  induction m using Nat.strongRecOn generalizing w
  rename_i m ih
  rcases firstRun w with all | ⟨a,b,rfl,top⟩
  · by_cases pos : 0 < turns k w full
    · exact each _ ⟨ok,all,pos⟩ bottom
    have eq : turns k w = fun _ => 0 := by
      funext x
      have := topLargest k w x
      omega
    rwa [eq]
  obtain ⟨left,right⟩ := splitSafe hk (a := a) (b := b) ok
  change turns k (plus a b) empty = 0 at bottom
  rw [combined] at bottom
  change P (turns k (plus a b))
  rw [combined]
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  change turns k a empty + turns k b empty = 0 at bottom
  exact combine _ _ (ih a.length (by omega) left (by omega) rfl)
    (ih b.length (by omega) right (by omega) rfl)

end Pinwheel.Collective.Colors
