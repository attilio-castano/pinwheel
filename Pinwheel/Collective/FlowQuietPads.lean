import Pinwheel.Collective.FlowQuietReceive
import Pinwheel.Collective.FlowQuietRace

/-! Connect a local proof to a pin history. Installation fixes the
instructions and count. The two output assertions separately say
when the participant pulls each wire low. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open Comparison (sink)
open CellRun

variable {a t u n k i f : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {g : Gate} {z : BitVec 3} {ops : List Instruction}

abbrev Signal := Nat → Prop

def never : Signal := fun _ => False

def Shows (s : Pins) (x y : Prop) : Prop :=
  s.levels = 0 ∧ (s.enabled[0] ↔ x) ∧ (s.enabled[1] ↔ y) ∧ s.enabled[2] = false

structure Sends (h : Execution a p) (x y : Signal) : Prop where
  pins : ∀ t, Shows (h.state t).pins (x t) (y t)
  endTime : ∃ u < 580, Done h u

structure Loaded (h : Execution a p) (ops : List Instruction) (n : Nat) : Prop extends Launch h n where
  atRow : ∀ {i op}, ops[i]? = some op → p.fetch i = some op

theorem loaded {image : Compiled ops {}} {e : Execution a image.program}
    (run : Launch e n) : Loaded e ops n := by
  refine ⟨run,?_⟩
  intro i op row
  rw [image.program_fetch i _]
  · exact row
  exact (List.getElem?_eq_some_iff.mp row).choose

theorem Loaded.guard (s : Loaded h (g.code f ++ ops) n)
    (lo : 96+g.low.val ≤ f) (hi : f ≤ 606+g.low.val) : Scheduled h g f n := by
  exact ⟨s.toLaunch,s.atRow (i:=0) rfl,s.atRow (i:=1) rfl,lo,hi⟩

theorem Loaded.arm (s : Loaded h ((block 0 f).op :: ops) n)
    (lo : 4 ≤ f) (hi : f ≤ 514) :
    Cut (h.state (91+f)) 1 n ∧ Drives h 0 0 (92+f) := by
  obtain ⟨b,d⟩ := lead s.accepted s.idle (s.atRow (i:=0) rfl) lo hi
  refine ⟨b,?_⟩
  intro i _ m
  by_cases e : i ≤ 90
  · exact s.before i e
  exact d i (by omega) m

theorem Shows.change {s : Pins} {x y a b : Prop}
    (v : Shows s x y) (ea : x ↔ a) (eb : y ↔ b) : Shows s a b := by
  rwa [← propext ea,← propext eb]

def delay (mask : BitVec 3) (d w : Nat) : Row :=
  {low := Fin.ofNat 256 (d-2), high := Fin.ofNat 256 (w-1), top := mask, stream := false}

structure Pulse (h : Execution a p) (j : BitVec 7) (z : BitVec 3) (t d w : Nat) : Prop where
  before : Drives h 0 (t+1) (t+1+d)
  drive : Drives h z (t+1+d) (t+1+d+w)
  clear : (h.state (t+1+d+w)).pins = {}
  cut : Cut (h.state (t+1+d+w)) (j+1) 0

theorem delayed {d w : Nat} (b : Cut (h.state t) j 0)
    (op : p.fetch j.toNat = some (delay z d w).op)
    (len : 2 ≤ d ∧ d ≤ 257) (wid : 1 ≤ w ∧ w ≤ 256) :
    Pulse h j z t d w := by
  obtain ⟨⟨m,n0⟩,c,last⟩ := emit (r:=delay z d w) b op rfl rfl rfl
  have low : (delay z d w).firstHigh (t+1) = t+1+d := by
    simp only [Row.firstHigh,delay,Fin.val_ofNat]
    omega
  have full : t+1+(delay z d w).period = t+1+d+w := by
    simp only [Row.period,delay,Fin.val_ofNat]
    omega
  rw [low] at m n0
  rw [full] at c n0 last
  exact ⟨m,n0,last,c⟩

theorem pin0 {x : Prop} [Decidable x] (same : (h.state i).pins = sink (if x then 1 else 0)) :
    Shows (h.state i).pins x False := by
  rw [same]
  by_cases a0 : x <;> simp [Shows,sink,a0]

end Machine

end Pinwheel.Collective.Flow.Quiet
