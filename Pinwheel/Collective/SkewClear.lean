import Pinwheel.Collective.SkewTest

/-! All banks clear at once. Just before an opportunity at t,
each live guard is already waiting for t−2, so its pins
must be released at t. This makes the t+1 sample safe on
every path, even if a pulse blocks the first tick. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Feedback.Drain (Fell)

variable {bus f t n j i v q r k : Nat} {p : Program} {h : Execution bus p}
variable {b : Prop}

def Primed (h : Execution bus p) (t n : Nat) :=
  ∃ f, f+2 = t ∧ Armed h f n ∧ Silent h f t

def Free (h : Execution bus p) (t : Nat) :=
  (h.state t).pins = {} ∧ (h.state (t+1)).pins = {}

def Ended (h : Execution bus p) (t : Nat) :=
  ∃ d, d < 2 ∧ Fell h (t+4+d) ∧ Resting h (t+5+d)

structure Drain (h : Execution bus p) (t k j : Nat) : Prop where
  live : j ≤ k → Primed h (t+10*j) (k-j+1)
  done : k < j → Ended h (t+10*k)

theorem Primed.wait (w : Primed h t n) : Armed h t n := by
  obtain ⟨f,rfl,a,b⟩ := w
  exact a.silent (by omega) b

theorem Primed.free (w : Primed h t n) : Free h t := by
  obtain ⟨f,rfl,a,b⟩ := w
  exact ⟨a.pins,a.rest (by omega) (by omega) b⟩

theorem Primed.step (w : Primed h t (n+2))
    (core : contact h (t+1)) (gap : Silent h (t+7) (t+10)) :
    Primed h (t+10) (n+1) := by
  obtain ⟨q,one,a,b⟩ := fires w.wait core
  refine ⟨t+8,rfl,(a.hit b).1.silent (by omega) ?_,?_⟩
  · exact fun i lo hi => gap i (by omega) (by omega)
  exact fun i lo hi => gap i (by omega) hi

theorem Primed.endAt (w : Primed h t 1) (last : Alignment.Final h t)
    (core : contact h (t+1)) : Ended h t := by
  obtain ⟨q,one,a,b⟩ := fires w.wait core
  obtain ⟨edge,_,free⟩ := a.finish (last.later (by omega)) b
  refine ⟨q-t,by omega,?_,?_⟩
  · rwa [show t+4+(q-t) = q+4 by omega]
  rwa [show t+5+(q-t) = q+5 by omega]

theorem Drain.free (now : Drain h t k j) : Free h (t+10*j) := by
  by_cases le : j ≤ k
  · exact (now.live le).free
  obtain ⟨d,lt,_,rest⟩ := now.done (by omega)
  exact ⟨rest _ (by omega),rest _ (by omega)⟩

theorem Drain.next (now : Drain h t k j)
    (last : Alignment.Final h t) (core : contact h (t+10*j+1))
    (gap : j < k → Silent h (t+10*j+7) (t+10*j+10)) : Drain h t k (j+1) := by
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · have w := now.live (by omega)
    rw [show k-j+1 = k-(j+1)+2 by omega] at w
    refine ⟨fun _ => ?_,fun _ => by omega⟩
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact w.step core (gap lt)
  · subst j
    have w := now.live (Nat.le_refl _)
    rw [Nat.sub_self] at w
    exact ⟨fun _ => by omega,fun _ => w.endAt (last.later (by omega)) core⟩
  exact ⟨fun _ => by omega,fun _ => now.done gt⟩

end Pinwheel.Collective.Skew
