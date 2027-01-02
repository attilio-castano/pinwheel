import Pinwheel.Collective.TimedEdge

/-! A group is one passive net. A sender's only private choice is
whether its interval is placed on the grid or finishes before it. -/
namespace Pinwheel.Collective.Timed

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe
open Allocation (copy quietPin together)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {x y z : Line}
variable {v : Fin 3} {lag : Lag}
variable {word : Line}

structure Veto where
  owner : Nat
  lo : Nat
  hi : Nat

abbrev Group := List Veto

def Veto.free (word : Line) (a : Veto) (j : Nat) :=
  word a.owner → j < a.lo ∨ a.hi ≤ j

def free (word : Line) (g : Group) (j : Nat) :=
  ∀ a ∈ g, Veto.free word a j

def Sender (x word : Line) (t : Nat) (a : Veto) :=
  ∃ f e, Mirror.Blocked x f e ∧
    (word a.owner → f+2 = t+4*a.lo ∧ e+2 = t+4*a.hi) ∧
    (¬word a.owner → e+2 ≤ t)

inductive Net (word : Line) (t : Nat) : Group → Line → Prop
  | nil : Net word t [] (fun _ => True)
  | add {x y : Line} {a : Veto} {g : Group} :
      Sender x word t a → Net word t g y → Net word t (a::g) (together x y)

structure Pass (word : Line) (g : Group) (s j : Nat) : Prop where
  up : s ≤ j
  clear : free word g j
  blocked : ∀ i, s ≤ i → i < j → ¬ free word g i

variable {a₀ : Veto} {g : Group}

theorem Sender.signal (drive : Sender x word t a₀) :
    Signal x t (a₀.free word) := by
  obtain ⟨f,e,mask,yes,no⟩ := drive
  intro j
  by_cases on : word a₀.owner
  · simp only [Veto.free,on,true_implies]
    exact mask.short (yes on).1 (yes on).2 j
  simp only [Veto.free,on,false_implies]
  exact ⟨fun _ => mask.blank (no on) (by omega),fun a => False.elim (a trivial)⟩

theorem Net.signal (wire : Net word t g x) : Signal x t (free word g) := by
  induction wire
  · intro j
    exact ⟨fun _ => trivial,fun no => False.elim (no (by simp [free]))⟩
  rename_i x y a g drive _ ih
  have eq : free word (a::g) = together (a.free word) (free word g) := by
    funext i
    simp [free,together]
  rw [eq]
  exact drive.signal.combine ih

theorem Pass.first (ok : Pass word g s j) :
    First (together (arrives s) (free word g)) j := by
  exact ⟨⟨ok.up,ok.clear⟩,fun i lt on => ok.blocked i on.1 lt on.2⟩

theorem Pass.mono {r l : Nat} (left : Pass word g s j)
    (right : Pass word g r l) (le : s ≤ r) : j ≤ l := by
  exact Nat.le_of_not_gt fun lt => left.blocked l (Nat.le_trans le right.up) lt right.clear

theorem operate (link : Listen h (together x y) t k) (arrival : Signal x t (arrives s))
    (drive : Net word t g y) (pass : Pass word g s j) (fit : j ≤ k) :
    Alarm h t j ∧ ∀ v lag, Signal (quietPin h v lag) (t+5) (arrives j) := by
  exact link.release (arrival.combine drive.signal) pass.first fit

end Pinwheel.Collective.Timed
