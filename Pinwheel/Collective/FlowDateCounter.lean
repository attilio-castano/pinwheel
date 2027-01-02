import Pinwheel.Collective.FlowDateSend
import Pinwheel.Collective.GuardClock

/-! Produce a date with the initial stream length and no data transaction. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle
variable {l : Fin 256} {q d e k : Nat}

def counter (l : Fin 256) : Profile := ⟨l,0,0,0⟩

def counting (l : Fin 256) := (counter l).instructionWith {} {}

structure Count (h : Execution a p) (l : Fin 256) (t q n : Nat) : Prop where
  live : (counter l).liveWith {} {} (h.state (t+2)) q n
  pc : (h.state (t+2)).pc = 0

structure Launch (h : Execution a p) (l : Fin 256) (f n : Nat) : Prop where
  row : p.fetch 0 = some (counting l)
  first : Fetch (h.state (f+1)) 0
  credit : (h.state (f+1)).remaining.toNat = n+1
  clear : (h.state (f+1)).countdown = 0
  quiet : (h.state (f+1)).pins = {}

theorem Launch.begin (x : Launch h l f n) : Count h l f (l.val+2) (n+1) := by
  have ph := x.first.1
  have pc : (h.state (f+1)).pc = 0 := BitVec.eq_of_toNat_eq x.first.2
  have nz : (h.state (f+1)).remaining ≠ 0#16 := by
    intro e
    have v := x.credit
    simp [e] at v
  constructor
  all_goals rw [show f+2=f+1+1 by omega,ticking h (by simp [ph,Phase.busy])]
  all_goals simp [Profile.liveWith,clock,engine,ph,pc,x.row,counting,Profile.instructionWith,
    nz,x.credit,x.clear,Profile.stride,Profile.stage,Profile.down,Profile.releases,counter,
    Program.Streaming.Cell.basePins]

theorem Count.quiet (x : Count h l t q n) : (h.state (t+2)).pins = {} := by
  simpa using x.live.2.2.2.2.2

theorem Count.busy (x : Count h l t q n) : (h.state (t+2)).phase.busy := by
  rw [x.live.2.2.1]
  unfold Profile.stage
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem testing (h : Execution a p) (l : Fin 256) (t : Nat) : (counter l).matchAt h t := by
  simp [Profile.matchAt,Profile.guard,counter,Guard.matches]

theorem Count.address (x : Count h l t q n) (spare : q = l.val+3 → 0 < n) :
    (h.state (t+3)).pc = 0 := by
  rw [ticking h x.busy]
  obtain ⟨op,bound,ph,rem,cd,_⟩ := x.live
  simp [Profile.stride,counter] at bound
  have safe : l.val+3 ≤ q → 0 < n := fun _ => spare (by omega)
  simp only [counter,Profile.stage] at ph rem
  have stages : q = 0 ∨ (q ≠ 0 ∧ q ≤ l.val+1) ∨ q = l.val+2 ∨ q = l.val+3 := by omega
  rcases stages with rfl|⟨nz,lt⟩|rfl|rfl
  all_goals simp [*] at ph
  all_goals simp [clock,engine,ph,op,Profile.instructionWith,Instruction.isStream,rem,counter,
    State.waitReady,Instruction.guard,Profile.guard,Guard.matches,Instruction.hasHighGuard]
  all_goals first | exact x.pc | split <;> first | exact x.pc | split <;> first | exact x.pc | exfalso; omega

theorem Count.step (x : Count h l t q ((q == 0).toNat+n))
    (spare : q = l.val+3 → 0 < n) :
    Count h l (t+1) (tick (l.val+4) q true) n := by
  refine ⟨?_,x.address (fun e => by have := spare e; omega)⟩
  have v := Profile.advanceWith (h:=h) (c:=counter l) (t:=t) (q:=q) (base:={}) (top:={})
    (n:=n) spare (by simpa [testing] using x.live)
  rw [testing] at v
  simpa [Profile.stride,counter] using v

theorem Count.cross (x : Count h l t q (n+1)) :
    Count h l (t+q+1) (l.val+3) n ∧ Drives h 0 (t+2) (t+q+3) := by
  induction q generalizing t
  · have v := Count.step (n:=n) (q:=0) (t:=t) (h:=h) (l:=l)
      (by simpa [Nat.add_comm] using x) (by omega)
    refine ⟨by simpa [tick] using v,?_⟩
    intro i a b
    rw [show i=t+2 by omega,x.quiet]; rfl
  rename_i q ih
  have v := Count.step (n:=n+1) (q:=q+1) (t:=t) (h:=h) (l:=l) (by simpa using x) (by omega)
  simp [tick] at v
  obtain ⟨y,d⟩ := ih v
  refine ⟨by rwa [show t+(q+1)+1=t+1+q+1 by omega],?_⟩
  intro i a b
  by_cases e : i=t+2
  · rw [e,x.quiet]; rfl
  exact d _ (by omega) (by omega)

end Pinwheel.Collective.Flow.Signal
