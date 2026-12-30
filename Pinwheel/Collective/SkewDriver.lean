import Pinwheel.Collective.SkewClamp

/-! A delayed clock pin between consecutive reservations.
Position zero denotes the initial boundary or the boundary
of the preceding symbol. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}
variable {mode : Duty}

def Driver (bus t n : Nat) (mode : Duty) (x : Line) :=
  ∃ (s : Spare bus) (l : Lag), Streams s.src mode t n ∧ x = l.sees s.on

variable {x y : Line} {b : Prop}

theorem boundary (go : Streams sp.src mode t n) (le : j ≤ n) :
    sp.on (t+mode.start+12*j) ↔ mode.passes 0 := by
  cases j
  · rw [Nat.mul_zero,Nat.add_zero,Alternate.Spare.on,
      go.before sp.spare (by omega) (Nat.le_refl _)]
    cases mode <;> decide
  rename_i j
  rw [Nat.mul_succ,←Nat.add_assoc,Alternate.Spare.on,
    (go.wave (j := j) (by omega) (by decide) (by decide)).2 sp.pin sp.spare]
  cases mode <;> decide

theorem position (go : Streams sp.src mode t n) (le : j ≤ n) (hi : d ≤ 12) :
    sp.on (t+mode.start+12*j+d) ↔ mode.passes d := by
  by_cases eq : d = 0
  · subst d; exact boundary go le
  exact (go.wave le (by omega) hi).2 sp.pin sp.spare

theorem Driver.window (go : Driver bus t n mode x) (le : j ≤ n)
    (lo : t+mode.start+12*j < i) (hi : i ≤ t+mode.start+12*j+12)
    (value : ∀ d, d ≤ 12 → t+mode.start+12*j+d ≤ i → i ≤ t+mode.start+12*j+d+1 →
      (mode.passes d ↔ b)) : x i ↔ b := by
  obtain ⟨sp,l,run,rfl⟩ := go
  have := l.now i
  have := l.prior i
  let d := l.tick i-(t+mode.start+12*j)
  have bound : d ≤ 12 := by unfold d; omega
  have eq : t+mode.start+12*j+d = l.tick i := by unfold d; omega
  rw [Lag.sees,←eq,position run le bound]
  exact value d bound (by omega) (by omega)

theorem Driver.off (go : Driver bus t n mode x)
    (opening : mode = .openA ∨ mode = .openB)
    (lo : t+mode.start+1 ≤ i+6) (hi : i ≤ t+mode.start+mode.cell.lowDuration.val+1) :
    ¬x i := by
  obtain ⟨sp,l,run,rfl⟩ := go
  have := l.now i
  have := l.prior i
  rw [Lag.sees]
  by_cases old : l.tick i ≤ t+mode.start
  · rw [Alternate.Spare.on,run.before sp.spare (by omega) old]
    grind
  let d := l.tick i-(t+mode.start)
  have eq : t+mode.start+12*0+d = l.tick i := by unfold d; omega
  have bound := mode.bounds
  rw [←eq,position run (Nat.zero_le _) (by omega)]
  rcases opening with rfl|rfl <;> simp [Duty.cell,Duty.passes] at hi ⊢ <;> omega

theorem Driver.final (go : Driver bus t n mode x) (gt : t+12*n+16 < i) : x i := by
  obtain ⟨sp,l,run,rfl⟩ := go
  have := l.prior i
  exact run.after (i := l.tick i) (by omega) sp.pin

end Pinwheel.Collective.Skew
