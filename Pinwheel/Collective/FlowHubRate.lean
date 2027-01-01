import Pinwheel.Collective.FlowHubStream
import Pinwheel.Collective.FlowHubToll

/-! Closing a cycle and closing a path cost different amounts.
Allow cheaper writes while retaining the same compiler. -/
namespace Pinwheel.Collective.Flow.Row

open Colors Screen Duplex

variable {n p q : Nat} {C : Type} {book : Row.Library (Fin n) C} {issue : C → Action (Fin n)}
  {f : SetOf n → SetOf n} {x : SetOf n} {w : List (Hub.Step (SetOf n))}

local instance rateEq : DecidableEq (SetOf n) := InPlace.equal

structure Rate (a : Library (Fin n) C) (p q : Nat) : Prop where
  upper : Bounded a p
  close : p ≤ q+q
  unit : 1 ≤ q
  write : ∀ d, (a.put d).length ≤ q

theorem Rate.block (h : Rate book p q) (s : Hub.Step (SetOf n)) :
    (book.block s).length ≤ if s.merge then q else p := by
  rw [Library.block,Library.center]
  split
  · rw [Library.write]
    split
    · exact Nat.zero_le _
    split
    · exact h.unit
    exact h.write _
  exact h.upper.star

theorem Rate.blocks (h : Rate book p q) : (w.flatMap book.block).length ≤ Hub.tariff p q w := by
  induction w
  · simp [Hub.tariff]
  rename_i s w ih
  rw [List.flatMap_cons,List.length_append]
  exact Nat.add_le_add (h.block s) ih

theorem Rate.stream (h : Rate book p q) :
    ((book.stream f).map issue).length ≤ (p+q)*2^n := by
  rw [List.length_map,Library.stream,←Colors.size n]
  exact Nat.le_trans h.blocks (Hub.cost h.close (Four.distinct n) enumerate)

theorem trio : Rate (Trio.book (Fin n)) 17 12 := by
  exact ⟨Trio.time,by decide,by decide,fun _ => by simp [Trio.book,Trio.put,Trio.stem]⟩

theorem duo : Rate (Duo.book (Fin n)) 12 6 := by
  exact ⟨Duo.time,by decide,by decide,fun _ => by simp [Duo.book,Duo.put,Duo.stem]⟩

theorem solo_stream :
    Moves (List.finRange n) (enroll x) (((Trio.book _).stream f).map Trio.lower) (enroll (f x)) ∧
    (((Trio.book _).stream f).map Trio.lower).length ≤ 29*2^n := by
  exact ⟨(Trio.correct List.mem_finRange).stream,trio.stream⟩

theorem ballot_stream (b : Bool) :
    Moves (List.finRange n) (enroll x) (((Duo.book _).stream f).map (Duo.emit b)) (enroll (f x)) ∧
    (((Duo.book _).stream f).map (Duo.emit b)).length ≤ 18*2^n := by
  exact ⟨(Duo.correct List.mem_finRange).stream,duo.stream⟩

end Pinwheel.Collective.Flow.Row
