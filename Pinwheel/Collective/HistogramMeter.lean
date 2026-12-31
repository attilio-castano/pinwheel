import Pinwheel.Collective.HistogramCalendar
import Pinwheel.Collective.DrainProfile

/-! A stride-four counter reports completion on output 1. Track
the remaining credit and the first possible assertion of that pin. -/
namespace Pinwheel.Collective.Histogram

open Cycle Program.StreamingReady Pipeline Feedback Feedback.Drain

variable {a t n q f i l j : Nat} {p r : Program} {h : Execution a p} {s : Execution a r}
variable {v : BitVec 2} {w : List Bool}

def meter (v : BitVec 2) : Profile := ⟨0,0,3,v⟩

def marker (h : Execution a p) (i : Nat) := (h.state i).pins.enabled[1]

def Silent (h : Execution a p) (f t : Nat) :=
  ∀ i, f ≤ i → i < t → marker h i = false

def Ready (h : Execution a p) (v : BitVec 2) (t q n : Nat) :=
  (meter v).live (h.state (t+2)) q n ∧ (h.state (t+2)).pc = 0

def Observer (p : Program) := p.fetch 1 = some .halt ∧ p.idle.enabled[1] = true

theorem Silent.join (x : Silent h f t) (y : Silent h t i) : Silent h f i := by
  intro j lo hi
  by_cases before : j < t
  · exact x _ lo before
  exact y _ (by omega) hi

theorem quietPin (live : (meter v).live (h.state i) q n) : marker h i = false := by
  rw [marker,live.2.2.2.2.2]
  split <;> simp [held]

theorem Ready.advance (pos : 0 < n)
    (st : Ready h v t q ((q == 0 && (meter v).matchAt h t).toNat + n)) :
    Ready h v (t+1) (tick 4 q ((meter v).matchAt h t)) n := by
  exact ⟨Profile.advance pos st.1,stays st.1 (by omega) st.2⟩

theorem Ready.consume (pos : 0 < n) (seen : (meter v).sees h t w)
    (st : Ready h v t q (hits 4 q w + n)) :
    Ready h v (t+w.length) (act 4 w q) n ∧ Silent h (t+2) (t+w.length+2) := by
  induction w generalizing t q
  · simp [hits] at st
    exact ⟨st,fun _ lo hi => False.elim (Nat.not_lt.mpr lo hi)⟩
  rename_i b w ih
  obtain ⟨e,after⟩ := seen
  subst b
  rw [hits,Nat.add_assoc] at st
  obtain ⟨endRow,silent⟩ := ih after (st.advance (n := hits 4 _ w + n) (by omega))
  rw [cons,List.length_cons,show t+(w.length+1) = t+1+w.length by omega]
  refine ⟨endRow,Silent.join ?_ silent⟩
  intro i lo hi
  rw [show i=t+2 by omega]
  exact quietPin st.1

theorem dark (miss : ∀ i, i < l → (meter v).matchAt h (t+i) = false) :
    (meter v).sees h t (off l) := by
  induction l generalizing t
  · trivial
  rename_i l ih
  rw [off,List.replicate_succ]
  refine ⟨miss 0 (by omega),ih ?_⟩
  intro i lt
  rw [show t+1+i = t+(i+1) by omega]
  exact miss _ (by omega)

theorem Ready.delay (pos : 0 < n) (miss : ∀ i, i < l → (meter v).matchAt h (t+i) = false)
    (st : Ready h v t q n) : Ready h v (t+l) (q-l) n ∧ Silent h (t+2) (t+l+2) := by
  have held := Ready.consume (q := q) pos (dark miss) (by simpa using st)
  simpa [show (off l).length = l by simp [off]] using held

end Pinwheel.Collective.Histogram
