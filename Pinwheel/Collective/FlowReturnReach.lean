import Pinwheel.Collective.FlowReturnSpecialize
import Pinwheel.Collective.FlowReturnObserve

/-! Every row of the six-job repair directory can matter. -/
namespace Pinwheel.Collective.Flow.Return

namespace Edit
open Observe

abbrev Input := Fin 64 × Fin 64
abbrev Roster := Fin 7 → Fin 8

def directoryRows (t : Roster) := List.ofFn fun i => (t i).val

def address (u : Input) : Fin 7 :=
  ⟨firstJob u.1 u.2, Nat.lt_succ_of_le found.1⟩

/-- Split the requested prefix into odd jobs at A and even jobs at B. -/
def witness : Fin 7 → Input
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (2,1)
  | 3 => (2,5)
  | 4 => (10,5)
  | 5 => (10,21)
  | _ => (42,21)

def readRow (r : Fin 8) (mask : Fin 16) := mask.val.testBit (Search.crew r.val)
def duty (mask : Fin 16) (r : Fin 8) (_ : Unit) := readRow r mask
def dates (r : Fin 8) (mask : Fin 16) := (812+12*Search.crew r.val, readRow r mask)

variable {x y : Roster} {a : Fin 16}

theorem covers : ∀ j, address (witness j) = j := by
  decide +kernel

theorem reach : Function.Surjective address := by
  exact fun j => ⟨_,covers j⟩

theorem assignment_at (x : Roster) (u : Input) :
    assigned u.1 u.2 (directoryRows x) = Search.crew (x (address u)) := by
  rw [assigned,Search.bookAt,directoryRows,List.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le found.1)]
  rfl

theorem answer_at (x : Roster) (u : Input) (q : Fin 16) :
    answer u.1 u.2 (directoryRows x) q = readRow (x (address u)) q := by
  rw [answer,assignment_at]
  rfl

theorem rowwise {κ β : Type} (f : Fin 8 → κ → β) :
    Same address f x y ↔ ∀ j q, f (x j) q = f (y j) q := by
  refine ⟨fun h j q => ?_, fun h i => h (address i)⟩
  simpa only [covers] using h (witness j) q

theorem direct_at (x : Roster) (q : Fin 16) :
    direct (directoryRows x) q = List.ofFn (fun j => readRow (x j) q) := by
  rw [direct,directoryRows,List.map_ofFn]
  rfl

theorem sufficient :
    (∀ u : Input, answer u.1 u.2 (directoryRows x) a = answer u.1 u.2 (directoryRows y) a) ↔
    direct (directoryRows x) a = direct (directoryRows y) a := by
  simp only [answer_at]
  rw [direct_at,direct_at]
  constructor
  · intro h
    apply congrArg List.ofFn
    funext j
    simpa only [covers] using h (witness j)
  intro h u
  have e := congrArg (fun r => r[(address u).val]?) h
  simpa only [List.getElem?_ofFn,dif_pos (address u).isLt,Option.some.injEq] using e

theorem crew_eq : ∀ i j : Fin 8,
    (∀ q, readRow i q = readRow j q) ↔ Search.crew i = Search.crew j := by
  decide +kernel

theorem uniform :
    (∀ (u : Input) (q : Fin 16), answer u.1 u.2 (directoryRows x) q =
      answer u.1 u.2 (directoryRows y) q) ↔ ∀ j, Search.crew (x j) = Search.crew (y j) := by
  simp only [answer_at]
  exact (rowwise readRow).trans (forall_congr' fun j => crew_eq (x j) (y j))

/-- Inspecting the crew date, even with just one fixed question, exposes as much as all masks. -/
theorem observe_date :
    (∀ u, dates (x (address u)) a = dates (y (address u)) a) ↔
    ∀ j, Search.crew (x j) = Search.crew (y j) := by
  constructor
  · intro h j
    have e := congrArg Prod.fst (h (witness j))
    simp only [dates,covers] at e
    omega
  intro h u
  simp [dates,readRow,h]

end Edit

end Pinwheel.Collective.Flow.Return
