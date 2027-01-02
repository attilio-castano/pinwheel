import Pinwheel.Collective.MirrorHold

/-! Listen to a shared pulse stream, optionally filtered by a
private early and late veto. Read complete awards from BUSY edges. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}

abbrev Taps := Lag → Line

def clear : Line := fun _ => True

def Transport (src : Taps) (t m : Nat) (z : Allocation.Stream) :=
  ∀ lag, Carries (src lag) t m z

def Listen (g : Shape) (h : Execution bus p) (src : Taps) (y : Line) (t m c : Nat) :=
  Setup g h t c ∧ ∃ lag a, Beat a t m ∧ ∀ i, t ≤ i+7 →
    (h.input i).rawInputs = Feedback.PairClock.pack (decide (a i ∧ src lag i)) (decide (y i))

def Filter (g : Shape) (h : Execution bus p) (src : Taps) (b : Bid) (t m c : Nat) :=
  ∃ y, Listen g h src y t m c ∧ Carries y t m b.wants

def Bursts (g : Shape) (h : Execution bus p) (t m c : Nat) (z : Allocation.Stream) :=
  ∃ x, Clocked g h x t m c ∧ Carries x t m z

variable {src : Taps}

theorem Listen.clock (link : Listen g h src y t m c) (sense : g.sense = true) :
    ∃ lag, Clocked g h (together (src lag) y) t m c := by
  obtain ⟨setup,lag,a,beat,pins⟩ := link
  refine ⟨lag,setup.launch,setup.last,a,beat,?_⟩
  intro i lo
  rw [sense,packed (pins i lo)]
  simp [together,and_assoc]

theorem Listen.pass (link : Listen copy h src clear t m n) (data : Transport src t m z) :
    Running copy h t m n z := by
  obtain ⟨lag,go⟩ := link.clock rfl
  have eq : together (src lag) clear = src lag := by
    funext i
    simp [together,clear]
  rw [eq] at go
  exact go.run (data _)

theorem Filter.wire (link : Filter g h src b t m c) (sense : g.sense = true)
    (data : Transport src t m z) : Bursts g h t m c (b.ask z) := by
  obtain ⟨y,listen,line⟩ := link
  obtain ⟨lag,go⟩ := listen.clock sense
  exact ⟨_,go,(data _).and line⟩

theorem Bursts.run (wire : Bursts g h t m c z) : Running g h t m c z := by
  obtain ⟨x,go,line⟩ := wire
  exact go.run line

theorem detected (tail : Tail n d z) (want : Tail n 0 b.wants)
    (room : endRow z n d + b.cap < m) (le : c ≤ b.cap) :
    ∃ j, Found (b.ask z) m (c+1) j := by
  obtain ⟨j,le',on⟩ := tail.credit want
  have count := more (b.ask z) (show j+1 ≤ m by omega)
  rw [on.complete] at count
  exact reach (Nat.zero_lt_succ _) (by omega)

theorem uniqueAlarm (a : Alarm h t i) (b : Alarm h t j) : i = j := by
  obtain ⟨e,le,on⟩ := b
  have := (a.read on).1
  unfold position at this
  omega

end Pinwheel.Collective.Mirror
