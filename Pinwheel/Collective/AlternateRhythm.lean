import Pinwheel.Collective.AlternateClamp

/-! A clock contract for one bank, with an absolute phase,
a short extra closed gap, then a new rate on the same wire. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}

structure Rhythm (clk : Nat → Prop) (lead t slots gap n : Nat) : Prop where
  start : ∀ i, t ≤ i+lead → i < t → ¬clk i
  cell : ∀ j, j < slots → ∀ d, d < 8 → (clk (t+8*j+d) ↔ d < 2)
  extra : ∀ i, t+8*slots ≤ i → i < t+8*slots+gap → ¬clk i
  clear : ∀ j, j ≤ n → clk (t+8*slots+gap+4*j)

structure Spare (bus : Nat) where
  src : Source bus
  pin : Fin 3
  spare : pin ≠ 0

def Spare.on (s : Spare bus) (i : Nat) := released s.src s.pin i

def Spare.runs (s : Spare bus) (mode : Duty) (t n : Nat) :=
  Served s.src mode.cell t (n+1)

variable {sp : Spare bus}

theorem Spare.runs.showAt {mode : Duty} (go : sp.runs mode t n) (le : j ≤ n)
    (lo : 0 < d) (hi : d ≤ 8) :
    sp.on (t+8*j+d) ↔ mode.passes d := by
  exact (Served.wave go (Nat.lt_succ_of_le le) lo hi).2 sp.pin sp.spare

theorem Spare.runs.final {mode : Duty} (go : sp.runs mode t n) (gt : t+8*n+8 < i) :
    sp.on i := by
  apply Served.after go _ sp.pin
  rw [Duty.size]
  omega

theorem Spare.initial {m : Duty} (go : sp.runs m t n) (mask : m ≠ .cut)
    (lo : t ≤ i+6) (hi : i ≤ t) : ¬sp.on i := by
  exact mt (Served.before go sp.spare lo hi).mp mask

theorem Spare.up (go : sp.runs .early t n) (lo : t ≤ i+6) (hi : i < t+2) :
    ¬sp.on i := by
  by_cases lt : i ≤ t
  · exact initial go (by decide) lo lt
  rw [show i = t+8*0+1 by omega,go.showAt (by omega) (by decide) (by decide)]
  decide

theorem Spare.down (go : sp.runs .late t n) (lo : t ≤ i+6) (hi : i < t+6) :
    ¬sp.on i := by
  by_cases lt : i ≤ t
  · exact initial go (by decide) lo lt
  rw [show i = t+8*0+(i-t) by omega,go.showAt (by omega) (by omega) (by omega)]
  simp [Duty.passes]
  omega

end Pinwheel.Collective.Alternate
