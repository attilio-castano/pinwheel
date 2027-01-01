import Pinwheel.Collective.FlowFourEdit

/-! All transformations and a fixed private-input load in four commands. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen Colors

variable {n : Nat} {x : SetOf n} {f : SetOf n → SetOf n}

local instance instEq : DecidableEq (SetOf n) := InPlace.equal

def compile (f : SetOf n → SetOf n) := (InPlace.edits f).flatMap (code (List.finRange n))

theorem universal : Moves (List.finRange n) (enroll x) (tape (compile f)) (enroll (f x)) := by
  rw [tape,compile,List.map_flatMap,List.map_flatMap]
  apply InPlace.program_ok
  intro e z
  exact moves (execute List.mem_finRange (List.nodup_finRange _) e)

theorem slots : (tape (compile f)).length ≤ (18*n+36)*2^n := by
  rw [tape,compile,List.map_flatMap,List.map_flatMap]
  apply InPlace.program_cost
  intro e
  simpa only [List.length_map,List.length_finRange] using edit_cost (g:=List.finRange n) e

variable {ι : Type} {g : List ι} {z : Mask ι}

def load (z : Mask ι) : List (Cmd ι) :=
  [.question (opposite z),.question everybody] ++ send z

theorem input (c : Covers g) : run g (forget initial) (load z) = enroll z := by
  have e : forget initial = flag (everybody : Mask ι) true := rfl
  rw [e,load,thenDo,sends]
  have h : run g (flag everybody true) [.question (opposite z),.question everybody] =
      flag everybody (seen g everybody (opposite z)) := by
    rw [show [Cmd.question (opposite z),.question everybody] =
        [.question (opposite z)] ++ [.question everybody] by rfl,thenDo]
    change Core.run g (Core.run g _ [Core.query (opposite z)]) [Core.invert ι] = _
    rw [Core.ask,Core.flip c]
    simp
  rw [h]
  cases v : seen g everybody (opposite z)
  · have a : z = everybody := by
      simpa [←Bool.not_eq_true,seen_iff,funext_iff,opposite,everybody,c _] using v
    subst z
    exact Core.save (x:=everybody) (y:=everybody) c
  apply Core.full_target c
  intro u
  simp [u,seen_iff,opposite,everybody] at v

def prefixCode (f : SetOf n → SetOf n) (x : SetOf n) := load x ++ compile f

theorem begin_table : Moves (List.finRange n) (forget initial) (tape (prefixCode f x)) (enroll (f x)) := by
  simp only [tape,prefixCode,List.map_append]
  exact (moves (input List.mem_finRange)).trans universal

theorem width : (tape (prefixCode f x)).length = (tape (compile f)).length + 5 := by
  rw [cost,cost,prefixCode,List.length_append]
  exact Nat.add_comm 5 _

end Pinwheel.Collective.Flow.Four
