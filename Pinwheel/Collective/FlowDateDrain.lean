import Pinwheel.Collective.FlowDateSend
import Pinwheel.Collective.SinkFinal

/-! A ready detector can publish its remaining credits on a second wire. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle Sink
variable {x : Profile} {y : Cursor}

def Dark (h : Execution a p) (s t : Nat) :=
  ∀ i, s ≤ i → i < t → (h.state i).pins.enabled[1] = false

def EndAt (h : Execution a p) (s t : Nat) :=
  Fetch (h.state t) 1 ∧ Dark h s (t+1)

theorem dark (e : (h.state i).pins = pin y.now) :
    (h.state i).pins.enabled[1] = false := by
  rw [e]
  cases y.now <;> rfl

theorem starts (v : On x h t y n) (a : t ≤ i) (b : i < t+2) :
    (h.state i).pins.enabled[1] = false := by
  rcases (by omega : i=t ∨ i=t+1) with rfl|q
  · exact dark v.now
  rw [q]
  exact dark (y:=⟨0,y.soon,false⟩) v.soon

theorem stop (v : On x h t y 1) (hit : x.matchAt h t)
    (due : y.due = 0) (hi : x.hi.val = 0) : EndAt h t (t+4) := by
  have s := v.fire hit due
  have q := s.terminal (by simp [move,due,tick,Profile.stride,hi])
  refine ⟨⟨q.1,by rw [q.2.1]; rfl⟩,?_⟩
  intro i a b
  by_cases e : i < t+2
  · exact starts v a e
  by_cases e : i < t+4
  · rw [v.quiet hit due (by omega) (by simp [beginTick,hi,e])]; rfl
  rw [show i=t+1+3 by omega,q.2.2]; rfl

theorem drain (v : On x h t y (n+1)) (due : y.due = 0) (hi : x.hi.val = 0)
    (all : ∀ i ≤ n, x.matchAt h (t+i*x.stride)) :
    EndAt h t (t+n*x.stride+4) := by
  induction n generalizing t y
  · simpa using stop v (by simpa using all _ (Nat.le_refl _)) due hi
  rename_i n ih
  have now := v.normal (by simpa using all 0 (by omega)) due (Nat.succ_pos _)
  rw [Nat.succ_mul,Nat.add_comm (n*x.stride),←Nat.add_assoc]
  have next := ih now.1 rfl (fun i _ => by
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (all (i+1) (by omega)))
  refine ⟨next.1,?_⟩
  intro i a b
  by_cases e : i < t+2
  · exact starts v a e
  by_cases e : i < t+x.stride
  · exact dark (y:=⟨0,_,false⟩) (now.2 i (by omega) (by omega))
  exact next.2 i (by omega) b

end Pinwheel.Collective.Flow.Signal
