import Pinwheel.Collective.FlowPivotEdit
import Pinwheel.Collective.FlowEditCompiler

/-! One physical site per data bit. No helper, auxiliary state register,
or intermediate policy read. A table contains at most 2^n edits. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen Colors

variable {n : Nat} {x : SetOf n} {f : SetOf n → SetOf n}

local instance instEq : DecidableEq (SetOf n) := InPlace.equal

def compile (f : SetOf n → SetOf n) := (InPlace.edits f).flatMap (code (List.finRange n))

def body (f : SetOf n → SetOf n) := (compile f).map Op.emit

def tape (f : SetOf n → SetOf n) (x : SetOf n) := seed x :: body f

theorem universal : Moves (List.finRange n) (enroll x) (body f) (enroll (f x)) := by
  rw [body,compile,List.map_flatMap]
  apply InPlace.program_ok
  intro e z
  exact moves (execute List.mem_finRange (List.nodup_finRange _) e)

theorem slots : (body f).length ≤ (12*n+48)*2^n := by
  rw [body,compile,List.map_flatMap]
  apply InPlace.program_cost
  intro e
  simpa only [List.length_map,List.length_finRange] using edit_cost (g:=List.finRange n) e

open Program.StreamingReady Pipeline

variable {i : Fin n} {a d t : Nat} {board : Inhibit.Board a (Fin n)}
  {p v : Program} {h : Execution a p} {rx : Execution d v}

theorem device (r : Readout board h rx (List.finRange n) t (tape f x) (solo i)) :
    let k := (body f).length+1
    Cadence.Sample rx (t+1) (stamp t (k+1) (k+(f x i).toNat)) (f x i = true) := by
  have m := seeded x (List.ne_nil_of_mem (List.mem_finRange i))
  have e : (fun j => bitState (x j)) = enroll x := by
    funext j
    simp [bitState,enroll,showAt,nobody]
  rw [e] at m
  apply (m.trans (universal (f:=f))).read (v:=f x i) _ r
  change any (List.finRange n) (enroll (f x)) (fun j => j == i) = f x i
  rw [any_singleton (List.mem_finRange i)]
  exact congrFun (enter (x:=f x)) i

end Pinwheel.Collective.Flow.Core
