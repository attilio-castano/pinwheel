import Pinwheel.Collective.MirrorReverse

/-! A forced timer computes the order-reversing map on dates. The
second input remains an ordinary strobe. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}

def inverse (x : Line) : Line := fun i => ¬ x i

open Feedback.PairClock (pack)

def Attached (g : Shape) (h : Execution bus p) (x : Line) (t m c : Nat) :=
  Setup g h t c ∧ ∃ a, Beat a t m ∧ ∀ i, t ≤ i+7 →
    (h.input i).rawInputs = pack (decide (x i)) (decide (a i))

def origin (t k : Nat) := t+12*(k+1)

def levelAfter (x : Line) (t s : Nat) := Level x t (fun j => s ≤ j)

theorem Attached.positive (link : Attached g h x t m c) (sense : g.sense = true) :
    Clocked g h x t m c := by
  obtain ⟨setup,a,beat,pins⟩ := link
  refine ⟨setup.launch,setup.last,a,beat,?_⟩
  intro i lo
  rw [sense,packed (pins i lo)]
  simp [and_comm]

theorem negative {a b : Bool} (line : (h.input i).rawInputs = pack a b) :
    contact h i false = (!a && b) := by
  rw [contact,line]
  cases a <;> cases b <;> decide +kernel

theorem Attached.invert (link : Attached timer h x t m c) :
    Clocked timer h (inverse x) t m c := by
  obtain ⟨setup,a,beat,pins⟩ := link
  refine ⟨setup.launch,setup.last,a,beat,?_⟩
  intro i lo
  rw [show timer.sense = false from rfl,negative (pins i lo)]
  simp [and_comm,inverse]

theorem Level.shift (on : Level x t z) (d : Nat) :
    Level x (t+12*d) (fun j => z (d+j)) := by
  intro j i lo hi
  exact on _ _ (by omega) (by omega)

theorem Level.next (on : Level x t (fun j => u < j)) :
    levelAfter x (t+12) u := by
  intro j i lo hi
  rw [show t+12 = t+12*1 by omega] at lo hi
  rw [on.shift 1 j i lo hi]
  omega

theorem reflect (link : Attached timer h (together x y) t m k)
    (count : Level x t (fun j => u < j)) (drive : Level y t (force n k))
    (pad : n ≤ k) (fit : k+n < m) :
    Alarm h t (k+(n-u)) ∧ ∀ v lag, levelAfter (quietPin h v lag) (origin t k) (n-u) := by
  have line : Level (inverse (together x y)) t (active n k u) := by
    intro j i lo hi
    simp only [inverse,together,active,count j i lo hi,drive j i lo hi]
  have stop : Found (active n k u) m (k+1) (k+(n-u)) := ⟨by omega,reverse pad⟩
  refine ⟨(link.invert.run (line.carries m)).time stop,?_⟩
  intro v lag j i lo hi
  have seen := outputLevel link.invert (line.carries m) stop timer_open v lag
  rw [seen.shift (k+1) j i lo hi]
  omega

end Pinwheel.Collective.Mirror
