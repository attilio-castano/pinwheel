import Pinwheel.Collective.SkewDriver

/-! Both clocks use staggered mask sources and a
common clearing schedule. Name the regions where the
clamp alone determines release. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}
variable {mode : Duty}
variable {x y c a b : Line} {slots lead last : Nat}

def Limited (bus t n : Nat) (z : Line) :=
  ∃ (q : Chip bus) (v : Fin 3) (l : Lag), Clamp q.run (t+12*n+10) n ∧ z = mask q.run v l

def shape (openPin closePin stop : Line) : Line := fun i => openPin i ∧ closePin i ∧ stop i

def Early (bus t n : Nat) (c : Line) :=
  ∃ x y z, Driver bus t n .openA x ∧ Driver bus t n .closeA y ∧ Limited bus t n z ∧ c = shape x y z

def Late (bus t n : Nat) (c : Line) :=
  ∃ x y z, Driver bus t n .openB x ∧ Driver bus t n .closeB y ∧ Limited bus t n z ∧ c = shape x y z

variable {z : Line} {u v' : Duty}

theorem Limited.before (stop : Limited bus t n z) (lt : i < t+12*n+10) : z i := by
  obtain ⟨q,v,l,go,rfl⟩ := stop
  exact go.before lt

theorem Limited.blank (stop : Limited bus t n z)
    (lo : t+12*n+10 < i) (hi : i < t+12*n+18) : ¬z i := by
  obtain ⟨q,v,l,go,rfl⟩ := stop
  exact go.shut (Nat.zero_le _) (by omega) (by omega)

theorem Limited.clear (stop : Limited bus t n z)
    (left : Driver bus t n u x) (right : Driver bus t n v' y) (le : j ≤ n) :
    shape x y z (t+12*n+18+10*j+1) := by
  refine ⟨left.final (by omega),right.final (by omega),?_⟩
  obtain ⟨q,v,l,go,rfl⟩ := stop
  rw [show t+12*n+18+10*j+1 = t+12*n+10+10*j+9 by omega]
  exact go.pass le

theorem Limited.shut (stop : Limited bus t n z) (lt : j < n) :
    quiet (shape x y z) (t+12*n+18+10*j+7) (t+12*n+18+10*j+10) := by
  obtain ⟨q,v,l,go,rfl⟩ := stop
  intro i lo hi on
  exact go.shut lt (by omega) (by omega) on.2.2

theorem openAt (left : Driver bus t n u x) (le : j ≤ n)
    (lo : t+u.start+12*j < i) (hi : i ≤ t+u.start+12*j+12)
    (yes : ∀ d, d ≤ 12 → t+u.start+12*j+d ≤ i → i ≤ t+u.start+12*j+d+1 → u.passes d) :
    x i := by
  apply (left.window le lo hi (b := True) ?_).mpr trivial
  exact fun d bound l h => iff_true_intro (yes d bound l h)

theorem shutAt (left : Driver bus t n u x) (le : j ≤ n)
    (lo : t+u.start+12*j < i) (hi : i ≤ t+u.start+12*j+12)
    (no : ∀ d, d ≤ 12 → t+u.start+12*j+d ≤ i → i ≤ t+u.start+12*j+d+1 → ¬u.passes d) :
    ¬x i := by
  apply (left.window le lo hi (b := False) ?_).mp
  exact fun d bound l h => iff_false_intro (no d bound l h)

end Pinwheel.Collective.Skew
