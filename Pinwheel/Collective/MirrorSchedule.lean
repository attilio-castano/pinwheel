import Pinwheel.Collective.MirrorDecision

/-! Obtain the strobe and input hypotheses at offsets from
a single train. Include even empty private windows. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src back : Taps}
variable {row : Row bus}

def Bar (x : Line) (t a b : Nat) :=
  (a = b ∧ ∃ f e, Blocked x f e ∧ e + 2 ≤ t) ∨
    ∃ f e, Blocked x f e ∧ f+2 = t+12*a ∧ e+2 = t+12*b

theorem delay (beat : Beat x t m) (pos : 0 < q) (ok : d+q ≤ m) :
    Beat x (t+12*d) q := by
  cases d
  · simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨beat.pre,fun j lt => beat.pulse j (by omega),fun j lt => beat.gap j (by omega)⟩
  rename_i d
  constructor
  · intro i lo hi
    exact beat.gap d (by omega) i (by omega) (by omega)
  · intro j lt
    rw [show t+12*(d+1)+12*j+1 = t+12*(d+1+j)+1 by omega]
    exact beat.pulse _ (by omega)
  intro j lt i lo hi
  exact beat.gap (d+1+j) (by omega) i (by omega) (by omega)

theorem phases (a : Beat x t m) (b : Beat y (t+6) m)
    (fit : 3*n + 2*(d+1) + 1 ≤ m) :
    Beat x (origin t (n+2*d)) (2*n+2) ∧
    Beat y (origin t (n+2*d)+6) (n+1) := by
  unfold origin
  rw [show t+12*(n+2*d+1)+6 = t+6+12*(n+2*d+1) by omega]
  exact ⟨delay a (by omega) (by omega),delay b (by omega) (by omega)⟩

theorem Bar.level (bar : Bar x t a w) :
    Level x t (fun j => j < a ∨ w ≤ j) := by
  rcases bar with ⟨rfl,f,e,h,le⟩|⟨f,e,h,lo,hi⟩
  · intro j i lo _
    exact iff_of_true (h.blank le (by omega)) (by omega)
  exact h.long lo hi

theorem Bar.window (before : Bar x t 0 u₁.start) (after : Bar y t u₁.stop n)
    (fit : u₁.stop ≤ n) : Carries (together x y) t m (u₁.bid n).wants := by
  apply Level.carries
  intro j i lo hi
  rw [together,before.level j i lo hi,after.level j i lo hi]
  simp only [Hall.Job.bid]
  have := u₁.proper
  omega

theorem Bar.drive (bar : Bar x t (n+1) (n+1+(k+1))) : Level x t (force n k) := by
  exact bar.level

theorem Bar.stop (bar : Bar x t (n-u₁.start) (n+1)) : Level x t (limit n (n-u₁.start)) := by
  exact bar.level

end Pinwheel.Collective.Mirror
