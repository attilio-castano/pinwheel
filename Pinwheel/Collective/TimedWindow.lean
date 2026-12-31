import Pinwheel.Collective.TimedPhase

/-! Distinguish the core sample from the three possible samples.
The first guard poll is exactly one tick before the grid. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}

def Signal (x : Line) (t : Nat) (z : Line) :=
  ∀ j, Aperture x (t+4*j) (z j)

structure Listen (h : Execution bus p) (x : Line) (t k : Nat) : Prop where
  start : ∃ f, Launch copy h f 0 ∧ f+6 = t
  last : Alignment.Final h t
  circuit : ∃ a, Beat a t k ∧ ∀ i, t ≤ i+1 →
    (h.input i).rawInputs = Feedback.PairClock.pack (decide (x i)) (decide (a i))

def First (z : Line) (j : Nat) := z j ∧ ∀ i, i < j → ¬ z i

def Alarm (h : Execution bus p) (t j : Nat) :=
  ∃ d, d < 2 ∧ Alternate.Edge h t (t+4*j+4+d)

def stamp (t i : Nat) := (i-(t+4))/4

theorem Signal.combine {a : Line} (left : Signal x t z) (right : Signal y t a) :
    Signal (together x y) t (together z a) := by
  intro j
  refine ⟨fun on => ⟨(left j).core on.1,(right j).core on.2⟩,?_⟩
  intro no i lo hi pair
  apply no
  exact ⟨byContradiction fun a => (left j).block a i lo hi pair.1,
    byContradiction fun a => (right j).block a i lo hi pair.2⟩

theorem Alarm.read (a : Alarm h t j) (edge : Alternate.Edge h t i) :
    stamp t i = j ∧ (i-(t+4))%4 < 2 := by
  obtain ⟨d,lt,seen⟩ := a
  rw [edge.unique seen,stamp]
  omega

theorem Listen.raw (link : Listen h x t k) :
    ∃ a, Beat a t k ∧ ∀ i, t ≤ i+1 → (contact h i ↔ a i ∧ x i) := by
  obtain ⟨a,beat,pins⟩ := link.circuit
  refine ⟨a,beat,?_⟩
  intro i lo
  rw [packed (pins i lo)]
  simp [and_comm]

theorem Listen.before (link : Listen h x t k) (data : Signal x t z)
    (hit : First z j) (fit : j ≤ k) : Silent h (t-1) (t+4*j) := by
  obtain ⟨a,beat,pins⟩ := link.raw
  intro i lo hi
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨pulse,yes⟩ := (pins i (by omega)).mp on
  by_cases early : i < t
  · exact beat.pre i (by omega) pulse
  let u := (i-t)/4
  have lt : u < j := by dsimp [u]; omega
  by_cases late : i = t+4*u+3
  · rw [late] at pulse
    exact beat.gap u (by omega) pulse
  exact (data u).block (hit.2 u lt) i (by dsimp [u] at *; omega)
    (by dsimp [u] at *; omega) yes

theorem Listen.poll (link : Listen h x t k) (data : Signal x t z)
    (hit : First z j) (fit : j ≤ k) :
    ∃ d, d < 2 ∧ Silent h (t-1) (t+4*j+d) ∧ contact h (t+4*j+d) := by
  have pre := link.before data hit fit
  by_cases now : contact h (t+4*j)
  · exact ⟨0,by decide,pre,now⟩
  obtain ⟨a,beat,pins⟩ := link.raw
  refine ⟨1,by decide,?_,(pins _ (by omega)).mpr ⟨beat.core _ fit,(data _).core hit.1⟩⟩
  intro i lo hi
  rcases Nat.lt_or_ge i (t+4*j) with lt|le
  · exact pre i lo lt
  rw [show i = t+4*j by omega]
  exact Bool.eq_false_iff.mpr now

end Pinwheel.Collective.Timed
