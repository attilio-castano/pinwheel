import Pinwheel.Collective.FlowDateCounter

/-! The first source pulse is exactly one date period later per additional credit. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle
variable {l : Fin 256} {q d e k : Nat}

theorem Count.last (x : Count h l t (l.val+3) 0) :
    Fetch (h.state (t+3)) 1 ∧ (h.state (t+3)).pins = {} := by
  rw [ticking h x.busy]
  obtain ⟨op,_,ph,rem,cd,_⟩ := x.live
  simp [Profile.stage,Profile.down,counter] at ph rem cd
  have zero : (h.state (t+2)).countdown = 0#8 := BitVec.eq_of_toNat_eq cd
  simp [Fetch,clock,engine,op,ph,rem,zero,x.pc,Profile.instructionWith,Instruction.isStream,
    Instruction.cell,State.lastCell,Program.Streaming.Cell.basePins,counter]

theorem Count.finish (x : Count h l t q (n+1)) :
    Fetch (h.state (t+q+(l.val+4)*n+4)) 1 ∧ Drives h 0 (t+2) (t+q+(l.val+4)*n+5) := by
  induction n generalizing t q
  · obtain ⟨y,d⟩ := x.cross
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨y.last.1,?_⟩
    intro i lo hi
    by_cases u : i < t+q+3
    · exact d i lo u
    rcases (by omega : i=t+q+1+2 ∨ i=t+q+1+3) with e|e
    · rw [e,y.quiet]; rfl
    rw [e,y.last.2]; rfl
  rename_i n ih
  obtain ⟨y,d⟩ := x.cross
  obtain ⟨v,z⟩ := ih y
  rw [Nat.mul_succ]
  refine ⟨by rwa [show t+q+((l.val+4)*n+(l.val+4))+4=t+q+1+(l.val+3)+(l.val+4)*n+4 by omega],?_⟩
  intro i lo hi
  by_cases u : i < t+q+3
  · exact d i lo u
  exact z i (by omega) (by omega)

theorem source (x : Launch h l f n) (tail : Tail p z r) :
    Sends h z (f+1) (f+(l.val+4)+3+(l.val+4)*n) (r.val+4) := by
  obtain ⟨v,w⟩ := x.begin.finish
  obtain ⟨dr,busy,rest⟩ := signal v tail.row tail.halt tail.idle
  rw [show f+(l.val+4)+3+(l.val+4)*n=f+(l.val+2)+(l.val+4)*n+4+1 by omega]
  refine ⟨?_,dr,?_,rest⟩
  · intro i lo hi
    by_cases e : i=f+1
    · rw [e,x.quiet]; rfl
    exact w _ (by omega) hi
  rwa [show f+(l.val+2)+(l.val+4)*n+4+1+(r.val+4)-1=f+(l.val+2)+(l.val+4)*n+4+(r.val+4) by omega]

end Pinwheel.Collective.Flow.Signal
