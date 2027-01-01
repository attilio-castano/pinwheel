import Pinwheel.Collective.FlowTrioEdit

/-! All n-bit transformations with direct data sites only and at most
51 slots per input row. A single A operation supplies private input. -/
namespace Pinwheel.Collective.Flow.Trio

open Screen Colors

variable {n : Nat} {x : SetOf n} {f : SetOf n → SetOf n}

local instance instEq : DecidableEq (SetOf n) := InPlace.equal

def compile (f : SetOf n → SetOf n) :=
  (InPlace.edits f).flatMap (code (List.finRange n))

def start (f : SetOf n → SetOf n) (x : SetOf n) := Cmd.A (opposite x) :: compile f

theorem universal : Moves (List.finRange n) (enroll x) (tape (compile f)) (enroll (f x)) := by
  rw [tape,compile,List.map_flatMap,List.map_flatMap]
  apply InPlace.program_ok
  intro e z
  exact ordered_move valid (execute List.mem_finRange e)

theorem slots : (tape (compile f)).length ≤ 51*2^n := by
  rw [tape,compile,List.map_flatMap,List.map_flatMap]
  apply InPlace.program_cost
  intro e
  exact edit_cost e

theorem load {ι : Type} {g : List ι} {z : Mask ι} (c : Covers g) :
    Moves g (forget Duplex.initial) (tape [.A (opposite z)]) (enroll z) := by
  apply ordered_move valid
  change step g (Core.A false everybody (opposite z)).emit (forget Duplex.initial) = _
  funext j
  have k : (answers g (Core.A false everybody (opposite z)).emit (forget Duplex.initial)).left = true := by
    rw [show (answers g (Core.A false everybody (opposite z)).emit (forget Duplex.initial)).left =
      any g (forget Duplex.initial) everybody from early_vote (v:=⟨everybody,opposite z⟩) (pay:=false)]
    exact any_iff.mpr ⟨j,c j,rfl,rfl⟩
  rw [step]
  generalize answers g _ _ = p at *
  change advance .ready p _ _ = _
  cases e : z j <;> simp [Core.A,Core.Op.emit,issue,opposite,enroll,showAt,nobody,e,k,advance]

theorem ready : Moves (List.finRange n) (forget Duplex.initial) (tape (start f x)) (enroll (f x)) := by
  exact (load List.mem_finRange).trans universal

end Pinwheel.Collective.Flow.Trio
