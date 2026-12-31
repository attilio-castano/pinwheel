import Pinwheel.Collective.AllocationResult

/-! A second use of a guard output. Sample in its own phase to
see if it has finished, six clocks later to read individual events. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}

def timer : Shape := ⟨{}, {enabled := 7}, false⟩

def Near (g : Shape) (h : Execution bus p) (t : Nat) :=
  ∀ i, t ≤ i+1 → i ≤ t+2 → (h.state i).pins = g.rest

theorem initial (go : Clocked g h x t m c) : Near g h t := by
  obtain ⟨f,start,rfl⟩ := go.launch
  obtain ⟨a,beat,wire⟩ := go.inputs
  intro i lo hi
  apply start.begin.1.rest (t := f+12) (by omega) hi
  intro i l r
  exact Bool.eq_false_iff.mpr (fun hit => beat.pre i (by omega) r ((wire i (by omega)).mp hit).1)

theorem held (go : Clocked g h x t m c) (line : Carries x t m z)
    (lt : j < m) (room : hits z j ≤ c) : Near g h (t+12*j) := by
  cases j
  · simpa using initial go
  rename_i j
  have a := go.run line
  have ready := a.ready (show j < m by omega) (Nat.le_trans (more z (Nat.le_succ j)) room)
  intro i lo hi
  by_cases on : z j
  · rw [hits,Pooling.bit,if_pos on] at room
    rw [show c-hits z j+1 = (c-hits z j-1)+2 by omega] at ready
    obtain ⟨d,le,w,e⟩ := a.trigger (by omega) on ready
    apply (w.hit e).1.rest (t := t+12*(j+1)) (by omega) hi
    exact fun i l r => a.gap j lt i (by omega) (by omega)
  exact ready.rest (by omega) hi (a.silent lt on)

theorem sampled (go : Clocked g h x t m c) (line : Carries x t m z)
    (stop : Found z m (c+1) u) (low : g.rest.enabled[v.val] = true)
    (lo : t+12*j ≤ i) (hi : i < t+12*j+3) :
    quietPin h v lag i ↔ u < j := by
  have := lag.now i
  have := lag.prior i
  by_cases done : u < j
  · obtain ⟨d,last⟩ := (go.run line).terminal stop
    have := last.lag
    simp [quietPin,Lag.sees,output,last.rest (lag.tick i) (by omega),done]
  have count := more z (show j ≤ u by omega)
  have bounds := stop.1
  have := stop.2.2
  have pins := held go line (j := j) (by omega) (by omega) (lag.tick i) (by omega) (by omega)
  simp [quietPin,Lag.sees,output,pins,low,done]

def IsOpen (g : Shape) :=
  ∀ v : Fin 3, g.rest.enabled[v.val]'v.isLt = true

theorem copy_open : IsOpen copy := by
  unfold IsOpen
  decide +kernel

theorem timer_open : IsOpen timer := by
  unfold IsOpen
  decide +kernel

def Level (x : Line) (t : Nat) (z : Allocation.Stream) :=
  ∀ j i, t+12*j ≤ i → i < t+12*j+3 → (x i ↔ z j)

theorem Level.carries (e : Level x t z) (m : Nat) : Carries x t m z := by
  intro j _
  exact ⟨(e j _ (by omega) (by omega)).mpr,fun no i a b => mt (e j i a b).mp no⟩

theorem outputLevel (go : Clocked g h x t m c) (line : Carries x t m z)
    (stop : Found z m (c+1) u) (low : IsOpen g) (v : Fin 3) (lag : Lag) :
    Level (quietPin h v lag) t (fun j => u < j) := by
  exact fun _ _ lo hi => sampled go line stop (low v) lo hi

end Pinwheel.Collective.Mirror
