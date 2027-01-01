import Pinwheel.Collective.FlowPivotEdit
import Pinwheel.Collective.FlowProgramTable

/-! One physical site per data bit. No helper, auxiliary state register,
or intermediate policy read. A table contains at most 2^n edits. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen Colors

variable {n : Nat} {x : SetOf n} {f : SetOf n → SetOf n}

local instance instEq : DecidableEq (SetOf n) := InPlace.equal

def compile (f : SetOf n → SetOf n) := (InPlace.edits f).flatMap (code (List.finRange n))

def body (f : SetOf n → SetOf n) := (compile f).map Op.emit

def tape (f : SetOf n → SetOf n) (x : SetOf n) := seed x :: body f

variable {es : List (InPlace.Edit (SetOf n))}

theorem sequence : run (List.finRange n) (enroll x) (es.flatMap (code (List.finRange n))) =
    enroll (es.foldl InPlace.edit x) := by
  induction es generalizing x
  · rfl
  rename_i e es ih
  rw [List.flatMap_cons,thenDo,execute List.mem_finRange (List.nodup_finRange _),ih,List.foldl_cons]

theorem universal : Moves (List.finRange n) (enroll x) (body f) (enroll (f x)) := by
  apply moves
  rw [compile,sequence,InPlace.edits,InPlace.eliminate]
  exact fun j m => False.elim (m (enumerate j))

theorem size : (es.flatMap (code (List.finRange n))).length ≤ (12*n+48)*es.length := by
  induction es
  · simp
  rename_i e es ih
  have u := edit_cost (g:=List.finRange n) e
  rw [List.length_finRange] at u
  rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
  omega

theorem slots : (body f).length ≤ (12*n+48)*2^n := by
  rw [body,List.length_map,compile,InPlace.edits,←Colors.size n]
  exact Nat.le_trans size (Nat.mul_le_mul_left _ InPlace.budget)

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
