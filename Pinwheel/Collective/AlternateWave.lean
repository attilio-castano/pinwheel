import Pinwheel.Collective.AlternateDuties

/-! Driver values at both sampling times. The two clock copies
use disjoint pins. Include the boundary in the clock formula. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}
variable {s : Source bus}
variable {mode : Duty} {v : Fin 3}

def released (s : Source bus) (v : Fin 3) (i : Nat) := high s.chip.run i v

theorem Served.wave (go : Served s mode.cell t n) (lt : j < n) (lo : 0 < d) (hi : d ≤ 8) :
    (released s 0 (t+8*j+d) ↔ s.data j ∨ d = 8) ∧
    ∀ v : Fin 3, v ≠ 0 → (released s v (t+8*j+d) ↔ mode.passes d) := by
  let u : Fin 8 := ⟨d-1,by omega⟩
  have word := mode.word (decide (n = j+1)) (s.data j) u
  have on := go.drive lt (d := u.val) (by rw [Duty.length]; exact u.isLt)
  rw [Duty.size,show t+8*j+1+u.val = t+8*j+d by unfold u; simp; omega] at on
  simp only [←on,show u.val+1 = d by dsimp [u]; omega,
    show (u.val = 7) = (d = 8) by apply propext; dsimp [u]; omega] at word
  obtain ⟨a,b,c⟩ := word
  constructor
  · simpa [released,high] using congrArg (fun v => v = true) a
  intro v ne
  have choice : v = 1 ∨ v = 2 := by omega
  rcases choice with rfl|rfl
  · simpa [released,high] using congrArg (fun v => v = true) b
  simpa [released,high] using congrArg (fun v => v = true) c

theorem Served.fast (go : Served s Alternate.fast t n) (lt : j < n) (lo : 0 < d) (hi : d < 4) :
    released s 0 (t+4*j+d) ↔ s.data j := by
  let u : Fin 4 := ⟨d-1,by omega⟩
  have word := fast.word (decide (n = j+1)) (s.data j) u
  have on := go.drive lt (d := u.val) (by exact u.isLt)
  rw [show Span.size Alternate.fast = 4 by rfl,
    show t+4*j+1+u.val = t+4*j+d by unfold u; simp; omega] at on
  rw [←on,decide_eq_false (show u.val ≠ 3 by unfold u; simp; omega),Bool.or_false] at word
  simpa [released,high] using congrArg (fun v => v = true) word

theorem Served.before (go : Served s mode.cell t n) (ne : v ≠ 0) (lo : t ≤ i+6) (hi : i ≤ t) :
    released s v i ↔ mode = .cut := by
  rw [released,high,(go.ready lo hi).2]
  have choice : v = 1 ∨ v = 2 := by omega
  rcases choice with rfl|rfl <;> cases mode <;> cases decide (n = 1) <;> decide +kernel

theorem Served.after (go : Served s c t n) (lt : t+Span.size c*n < i) (v : Fin 3) :
    released s v i := by
  rw [released,high,go.rest lt]
  simp

end Pinwheel.Collective.Alternate
