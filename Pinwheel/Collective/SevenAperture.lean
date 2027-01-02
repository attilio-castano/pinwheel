import Pinwheel.Collective.SevenSplit

/-! One pulse, staggered observers. Dates below are raw
input times. Budget zero means an unbounded wait. The fault can
choose any one common delivered waveform. Each honest sender has
one lag, the same for every destination. -/
namespace Pinwheel.Collective.Seven.Aperture

structure Pulse where
  start : Nat
  extra : Nat
  budget : Nat
  early : Nat
  late : Nat
  offset : 2 ≤ start
  range : early ≤ late

namespace Pulse

variable (p : Pulse)

def active (d t : Nat) := p.start + d ≤ t ∧ t ≤ p.start + d + p.extra

def first (b : Bool) := if b then p.start + p.extra else 1

def hears (b : Bool) (t : Nat) :=
  p.first b ≤ t ∧ (p.budget = 0 ∨ t < p.first b + p.budget)

def fits :=
  p.extra ≤ p.early ∧ p.late ≤ p.early + p.extra ∧
    (p.budget = 0 ∨ p.start + p.extra + p.late ≤ p.budget)

end Pulse

structure Group (p : Pulse) where
  fault : Participant
  wave : Nat → Prop
  vote : Participant → Bool
  lag : Participant → Nat
  range : ∀ i, i ≠ fault → p.early ≤ lag i ∧ lag i ≤ p.late

namespace Group

variable {p : Pulse} (g : Group p)

def both (t : Nat) := ∀ b, ∃ i, bank i = b ∧
  ((i = g.fault ∧ g.wave t) ∨
   (i ≠ g.fault ∧ g.vote i = true ∧ p.active (g.lag i) t))

def yes (i : Participant) := ∃ t, p.hears (g.vote i) t ∧ g.both t

structure Correct : Prop where
  agree : ∀ i j, i ≠ g.fault → j ≠ g.fault → (g.yes i ↔ g.yes j)
  valid : ∀ b, (∀ i, i ≠ g.fault → g.vote i = b) →
    ∀ j, j ≠ g.fault → (g.yes j ↔ b = true)

end Group

variable {p : Pulse} {g : Group p} {t u d : Nat} {b : Bool}

theorem Group.source (both : g.both t) :
    ∃ i, i ≠ g.fault ∧ g.vote i = true ∧ p.active (g.lag i) t := by
  obtain ⟨i,side,h|h⟩ := both (!(bank g.fault))
  · rw [h.1] at side
    cases m : bank g.fault <;> simp [m] at side
  exact ⟨i,h⟩

theorem Pulse.audible (fit : p.fits) (lag : p.early ≤ d ∧ d ≤ p.late)
    (inside : p.active d t) (b) : p.hears b t := by
  have bound := p.offset
  unfold fits active at *
  cases b <;> simp [hears,first] <;> omega

theorem Group.unanimous (all : ∀ i, i ≠ g.fault → g.vote i = true)
    (fit : p.fits) : g.both (p.start+p.late) := by
  intro b
  obtain ⟨i,side,live⟩ := (seven (some g.fault)).witness b
  have good : i ≠ g.fault := Ne.symm (by simpa [failed] using live)
  have span := g.range i good
  exact ⟨i,side,.inr ⟨good,all i good,by unfold Pulse.active; have := fit.2.1; omega⟩⟩

theorem Pulse.sound (fit : p.fits) (g : Group p) : g.Correct := by
  have common (i) : g.yes i ↔ ∃ t, g.both t := by
    constructor
    · rintro ⟨t,_,pair⟩
      exact ⟨t,pair⟩
    rintro ⟨t,pair⟩
    obtain ⟨j,good,_,on⟩ := Group.source pair
    exact ⟨t,audible fit (g.range j good) on _,pair⟩
  constructor
  · exact fun i j _ _ => (common i).trans (common j).symm
  intro b all i _
  rw [common]
  constructor
  · rintro ⟨t,pair⟩
    obtain ⟨j,good,vote,_⟩ := Group.source pair
    exact (all j good).symm.trans vote
  rintro rfl
  exact ⟨_,Group.unanimous all fit⟩

end Pinwheel.Collective.Seven.Aperture
