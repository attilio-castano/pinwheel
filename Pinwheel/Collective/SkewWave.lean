import Pinwheel.Collective.SkewDuties

/-! All twelve driven positions, and both spare clock outputs. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}
variable {mode : Duty}

def Streams (s : Source bus) (mode : Duty) (t n : Nat) :=
  Served s mode.cell (t+mode.start) (n+1)

theorem Streams.wave (go : Streams s mode t n) (le : j ≤ n) (lo : 0 < d) (hi : d ≤ 12) :
    (released s 0 (t+mode.start+12*j+d) ↔ s.data j ∨ d = 12) ∧
    ∀ v : Fin 3, v ≠ 0 → (released s v (t+mode.start+12*j+d) ↔ mode.passes d) := by
  let u : Fin 12 := ⟨d-1,by omega⟩
  have word := mode.word (decide (n+1 = j+1)) (s.data j) u
  have on := Served.drive go (Nat.lt_succ_of_le le) (d := u.val) (by rw [Duty.length]; exact u.isLt)
  rw [Duty.size,show t+mode.start+12*j+1+u.val = t+mode.start+12*j+d by dsimp [u]; omega] at on
  simp only [←on,show u.val+1 = d by dsimp [u]; omega,
    show (u.val = 11) = (d = 12) by apply propext; dsimp [u]; omega] at word
  obtain ⟨a,b,c⟩ := word
  constructor
  · simpa [released,high] using congrArg (fun v => v = true) a
  intro v ne
  have choice : v = 1 ∨ v = 2 := by omega
  rcases choice with rfl|rfl
  · simpa [released,high] using congrArg (fun v => v = true) b
  simpa [released,high] using congrArg (fun v => v = true) c

theorem fast.data (go : Served s fast t n) (lt : j < n) (lo : 0 < d) (hi : d < 6) :
    released s 0 (t+6*j+d) ↔ s.data j := by
  let u : Fin 6 := ⟨d-1,by omega⟩
  have word := fast.word (decide (n = j+1)) (s.data j) u
  have on := go.drive lt (d := u.val) (by exact u.isLt)
  rw [show Span.size fast = 6 by rfl,show t+6*j+1+u.val = t+6*j+d by dsimp [u]; omega] at on
  rw [←on,decide_eq_false (show u.val ≠ 5 by dsimp [u]; omega),Bool.or_false] at word
  simpa [released,high] using congrArg (fun v => v = true) word

theorem Streams.before (go : Streams s mode t n) (ne : v ≠ 0)
    (lo : t+mode.start ≤ i+6) (hi : i ≤ t+mode.start) :
    released s v i ↔ mode = .closeA ∨ mode = .closeB := by
  rw [released,high,(Served.ready go lo hi).2]
  have choice : v = 1 ∨ v = 2 := by omega
  rcases choice with rfl|rfl <;> cases mode <;> cases decide (n+1 = 1) <;> decide +kernel

theorem Streams.after (go : Streams s mode t n)
    (gt : t+12*n+15 < i) (v : Fin 3) : released s v i := by
  apply Served.after go _ v
  have := mode.bounds
  rw [Duty.size]
  omega

end Pinwheel.Collective.Skew
