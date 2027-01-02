import Pinwheel.Collective.FlowEdit

/-! Every n-bit transformation in at most 3·2^n broadcast instructions.
The price of the OR implementation is n+4 sites and 15 slots per instruction. -/
namespace Pinwheel.Collective.Flow.InPlace

open Logic Colors

variable {n : Nat} {a b x y : SetOf n} {i j : Fin n} {m : Bool}

local instance instEq : DecidableEq (SetOf n) := equal

def edits (f : SetOf n → SetOf n) := reduce f (rows n)

def program (f : SetOf n → SetOf n) := (edits f).flatMap emit

variable {es : List (Edit (SetOf n))} {f : SetOf n → SetOf n}

theorem unroll : (es.flatMap emit).foldl tick x = es.foldl edit x := by
  induction es generalizing x
  · rfl
  rename_i e es ih
  rw [List.flatMap_cons,List.foldl_append,emits,ih,List.foldl_cons]

theorem size : (es.flatMap emit).length ≤ 3*es.length := by
  induction es
  · simp
  rename_i e es ih
  rw [List.flatMap_cons,List.length_append,List.length_cons]
  have := bounded e
  omega

theorem universal : scratch.run (List.finRange n) x (program f) = f x := by
  change ((reduce f (rows n)).flatMap emit).foldl tick x = _
  rw [unroll,eliminate]
  exact fun j m => False.elim (m (enumerate j))

theorem count : (program f).length ≤ 3*2^n := by
  rw [program,←Colors.size n]
  exact Nat.le_trans size (Nat.mul_le_mul_left _ budget)

theorem ordinary {u : Update (Fin n)} (h : u ∈ program f) : u.short = false := by
  obtain ⟨e,_,k⟩ := List.mem_flatMap.mp h
  exact legal e u k

theorem permitted : ∀ u ∈ program f, Logic.allowed true u := by
  intro u h
  simp [Logic.allowed,Logic.legal,ordinary h]

def body (f : SetOf n → SetOf n) :=
  (program f).flatMap (scratch.code true)

def layout (n : Nat) := scratch.ports (List.finRange n) true

theorem direct :
    Moves (layout n) (scratch.pool x) (body f) (scratch.pool (f x)) := by
  have h : Moves (layout n) (scratch.pool x) (body f)
      (scratch.pool (scratch.run (List.finRange n) x (program f))) :=
    Moves.fold (step:=tick) (compile:=scratch.code true)
      (fun _ m v => scratch_ok.block (permitted _ m) (List.finRange n) v)
  rwa [universal] at h

theorem sites : (layout n).length = n + 4 := by
  rw [layout,scratch_size,List.length_finRange]
  rfl

theorem exact_length : (body f).length = 15*(program f).length := by
  rw [body,List.length_flatMap]
  have k : ((program f).map fun u => (scratch.code true u).length) =
      (program f).map fun _ => 15 := by
    apply List.map_congr_left
    intro u h
    rw [scratch_ok.time (permitted _ h),ordinary h]
    rfl
  rw [k,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem slots : (body f).length ≤ 45*2^n := by
  rw [exact_length]
  have k := count (f:=f)
  omega

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {t p c : Nat} {b : Board p (Logic.Port (Fin n ⊕ Bool))}
  {u : Program} {mtr : Execution p u} {v : Program} {rx : Execution c v}

theorem device (r : Readout b mtr rx (layout n) t
    (scratch.compile true x (program f)) (query scratch i)) :
    let k := 15*(program f).length+1
    Sample rx (t+1) (Duplex.stamp t (k+1) (k+(f x i).toNat)) (f x i = true) := by
  have q := scratch_ok.device permitted (List.mem_finRange i) r
  have sz : (scratch.compile true x (program f)).length = 15*(program f).length+1 :=
    congrArg Nat.succ exact_length
  rwa [universal,sz] at q

end Pinwheel.Collective.Flow.InPlace
