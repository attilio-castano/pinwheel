import Init

/-! Use the time of a raw sample as an address.
A subscriber moves a wait earlier, then returns the borrowed
clocks before speaking. This file only uses arithmetic. -/
namespace Pinwheel.Collective.Flow.Quiet

abbrev Lag := Fin 3

def slot (i : Nat) := 256 + 36*i

def During (t a w : Nat) := a ≤ t ∧ t < a+w

/-- Position 0 for a skipped stream, 9 for an immediate match,
14 through 16 after a losing wait. -/
def Position (u : Nat) := u = 0 ∨ u = 9 ∨ 14 ≤ u ∧ u ≤ 16

/-- Position at the target pad, after an integral delay. -/
def arrives (i u d t : Nat) := During t (slot i - 11 + u + d) 7

/-- Within a slot, the guard opens at an advance of s ticks.
The wire may contain other dates. -/
def low (s i j u d t : Nat) := arrives i u d (slot j - s + t)

/-- No foreign date, one answer independent of delay, and an
8-sample guard returns immediately or after 5 to 7 misses. -/
def Robust (s : Nat) : Prop := ∀ u, Position u → ∀ d ≤ 2,
  (∀ i j t, t < 8 → low s i j u d t → i = j) ∧
  (∀ j, low s j j u d 0 ↔ low s j j u 0 0) ∧
  (∀ j, low s j j u d 0 → (∀ t < 5, low s j j u d t) ∧ ¬low s j j u d 7)

variable {s u i j d t : Nat}

theorem advances (one : s < 36) : Robust s ↔ s = 0 ∨ s = 9 ∨ 12 ≤ s ∧ s ≤ 22 := by
  constructor
  · intro h
    have a := (h 0 (Or.inl rfl) 2 (by decide)).2.1 1
    have b := (h 9 (Or.inr (Or.inl rfl)) 2 (by decide)).2.1 1
    have c : low s 1 1 0 0 0 → low s 1 1 0 0 4 := fun y =>
      ((h 0 (Or.inl rfl) 0 (by decide)).2.2 1 y).1 4 (by decide)
    have prior (u d) (z : Position u) (e : d ≤ 2) : ¬low s 0 1 u d 0 :=
      fun y => Nat.zero_ne_one ((h u z d e).1 0 1 0 (by decide) y)
    have late := prior 16 2 (by unfold Position; decide) (by decide)
    have late0 := prior 16 0 (by unfold Position; decide) (by decide)
    have grant := prior 9 0 (by unfold Position; decide) (by decide)
    unfold low arrives During slot at a b c late late0 grant
    omega
  intro modes u pos d le
  unfold Position at pos
  unfold low arrives During slot
  refine ⟨?_,?_,?_⟩
  · intros; omega
  · intro; omega
  intro j y
  exact ⟨by intros; omega,by omega⟩

inductive Probe where
  | grant | skip | ignore
  deriving Repr, DecidableEq

def Probe.advance : Probe → Nat
  | .grant => 0
  | .skip => 9
  | .ignore => 18

def Probe.reject (p : Probe) (u : Nat) : Prop :=
  (p = .grant ∧ u = 9) ∨ (p = .skip ∧ u = 0)

/-- Read an earlier date. Distances past the beginning clamp to
the empty slot zero. Normally the compiler picks an occupied date. -/
structure Dial where
  back : Nat := 0
  what : Probe := .grant
  deriving Repr, DecidableEq

def Dial.atSlot (v : Dial) (j : Nat) := j-v.back
def Dial.first (v : Dial) (j : Nat) := slot (v.atSlot j) - v.what.advance
def Dial.refund (v : Dial) (j : Nat) := slot j - v.first j

abbrev Tap := Fin 5
abbrev Settings := Nat → Dial

variable (v : Dial) {a : Tap}

theorem Dial.bounds : 238 ≤ v.first j ∧ v.first j ≤ slot j ∧
    v.first j + v.refund j = slot j := by
  simp only [first,refund,atSlot,slot]
  cases v.what <;> simp only [Probe.advance] <;> omega

theorem Dial.isolated (p : Position u) (small : t < 8)
    (h : arrives i u a.val (v.first j+t)) : i = v.atSlot j := by
  unfold Position at p
  unfold arrives During first slot at h
  cases e : v.what <;> rw [e] at h <;> simp only [Probe.advance] at h <;> omega

theorem Dial.test (p : Position u) :
    arrives i u a.val (v.first j) ↔ i = v.atSlot j ∧ a.val ≤ 2 ∧ v.what.reject u := by
  unfold Position at p
  unfold arrives During first slot
  cases v.what <;> simp [Probe.reject,Probe.advance] <;> omega

theorem Dial.occupied (eq : i = v.atSlot j) (short : a.val ≤ 2)
    (p : v.what.reject u) :
    arrives i u a.val (v.first j+t) ↔ t < 5 + a.val := by
  unfold arrives During first slot
  rcases p with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rw [h,eq] <;> simp only [Probe.advance] <;> omega

end Pinwheel.Collective.Flow.Quiet
