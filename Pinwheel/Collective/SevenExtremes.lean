import Pinwheel.Collective.SevenAperture

/-! Two tests generate the entire timing contract.
One yes and one hostile tick force equality of both listening
windows on every possible pulse. Unanimity at opposite extremes
forces an overlap in that common window. -/
namespace Pinwheel.Collective.Seven.Aperture

variable {p : Pulse} {g : Group p} {t u d : Nat} {b : Bool}

def spike (p : Pulse) (d t : Nat) (ok : p.early ≤ d ∧ d ≤ p.late) : Group p :=
  ⟨3, fun u => u = t, fun i => decide (i = 0), fun _ => d, fun _ _ => ok⟩

def limits (p : Pulse) : Group p :=
  ⟨3, fun _ => False, fun _ => true, fun i => if bank i then p.late else p.early,
    fun _ _ => by have := p.range; split <;> omega⟩

theorem spike_both (ok : p.early ≤ d ∧ d ≤ p.late) (on : p.active d t) :
    (spike p d t ok).both u ↔ u = t := by
  constructor
  · intro both
    obtain ⟨i,side,h|h⟩ := both true
    · exact h.2
    have e : i = 0 := of_decide_eq_true h.2.1
    subst i
    contradiction
  rintro rfl b
  cases b
  · exact ⟨0,rfl,.inr ⟨show (0 : Participant) ≠ 3 by decide,rfl,on⟩⟩
  exact ⟨3,rfl,.inl ⟨rfl,rfl⟩⟩

theorem single (works : ∀ g : Group p, g.Correct)
    (ok : p.early ≤ d ∧ d ≤ p.late) (on : p.active d t) :
    p.hears true t ↔ p.hears false t := by
  have agree := (works (spike p d t ok)).agree 0 1 (show (0 : Participant) ≠ 3 by decide) (show (1 : Participant) ≠ 3 by decide)
  simp only [Group.yes,spike_both ok on,and_comm,exists_eq_left] at agree
  exact agree

theorem overlap (works : ∀ g : Group p, g.Correct) :
    ∃ t, p.hears true t ∧ p.active p.early t ∧ p.active p.late t := by
  have v := (works (limits p)).valid true (fun _ _ => rfl) 0 (show (0 : Participant) ≠ 3 by decide)
  obtain ⟨t,hear,both⟩ := v.mpr rfl
  have received (b : Bool) : p.active (if b then p.late else p.early) t := by
    obtain ⟨i,side,bad|good⟩ := both b
    · exact False.elim bad.2
    simpa [limits,side] using good.2.2
  exact ⟨t,hear,received false,received true⟩

theorem criterion (p : Pulse) : (∀ g : Group p, g.Correct) ↔ p.fits := by
  refine ⟨fun works => ?_, Pulse.sound⟩
  obtain ⟨t,yes,left,right⟩ := overlap works
  have range := p.range
  have start := p.offset
  have no := (single works ⟨Nat.le_refl _,range⟩ left).mp yes
  have early := single works ⟨Nat.le_refl _,range⟩ (t:=p.start+p.early) (by unfold Pulse.active; omega)
  simp [Pulse.hears,Pulse.first,Pulse.active] at yes left right no early
  unfold Pulse.fits
  refine ⟨by omega,by omega,?_⟩
  apply Classical.byContradiction
  intro small
  have late := single works ⟨range,Nat.le_refl _⟩ (t:=p.budget+1) (by unfold Pulse.active; omega)
  simp [Pulse.hears,Pulse.first] at late
  omega

/-- Can we program a width for this uncertainty and budget? -/
theorem program (p : Pulse) :
    (∃ h, ∀ g : Group {p with extra := h}, g.Correct) ↔
      p.late ≤ 2*p.early ∧ (p.budget = 0 ∨
        p.start + (p.late-p.early) + p.late ≤ p.budget) := by
  simp only [criterion,Pulse.fits]
  have bound := p.range
  constructor
  · rintro ⟨h,size,spread,limit⟩
    omega
  intro fit
  exact ⟨p.late-p.early,by omega⟩

/-- Reprogram the shortest pulse without increasing the budget. -/
theorem minimum (p : Pulse) (ok : ∀ g : Group p, g.Correct) :
    p.late - p.early ≤ p.extra ∧
    ∀ g : Group {p with extra := p.late - p.early}, g.Correct := by
  rw [criterion] at ok ⊢
  unfold Pulse.fits at *
  simp only
  omega

end Pinwheel.Collective.Seven.Aperture
