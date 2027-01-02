import Pinwheel.Collective.FlowDateFirst

/-! A sharp timing budget for reading a pulse at both native strobe times. -/
namespace Pinwheel.Collective.Flow.Return

open Line

variable {d u c b w x j k n t a : Nat} {g : Nat → Nat → Prop}

/-- One strobe pair per slot. Its displacement may vary by slot. -/
def Tick (c t : Nat) := ∃ x ≤ c, t = x ∨ t = x+2

def Exact (d u c w : Nat) := ∀ (g : Nat → Nat → Prop) (j t : Nat), Tick c t →
    (On 12 d w g (12*j+(u+t)) ↔ Present d g j)

def Fits (d u c w : Nat) :=
  d ≤ u ∧ u+c+2 < 12 ∧ u+c+2 < w ∧ w+d ≤ 12+u

def one (j a k b : Nat) := k = j ∧ b = a

theorem first : Tick c 0 := by
  exact ⟨0,by omega,Or.inl rfl⟩

theorem last : Tick c (c+2) := by
  exact ⟨c,by omega,Or.inr rfl⟩

theorem fits (h : Fits d u c w) : Exact d u c w := by
  intro g j t time
  have e : t ≤ c+2 := by obtain ⟨_,_,_⟩ := time; omega
  unfold Fits at h
  exact sample (by omega) (by omega) (by omega) (by omega)

theorem necessary (h : Exact d u c w) : Fits d u c w := by
  have lower := (h (one 0 d) 0 0 first).mpr ⟨d,⟨rfl,rfl⟩,Nat.le_refl _⟩
  have upper := (h (one 0 0) 0 (c+2) last).mpr ⟨0,⟨rfl,rfl⟩,by omega⟩
  have early := h (one 1 0) 0 (c+2) last
  have late := h (one 0 d) 1 0 first
  simp [On,Present,one] at lower upper early late
  unfold Fits
  omega

theorem width : (∃ u w, Exact d u c w) ↔ d+c ≤ 9 := by
  constructor
  · rintro ⟨u,w,h⟩
    have a := necessary h
    unfold Fits at a
    omega
  exact fun _ => ⟨d,12,fits (by unfold Fits; omega)⟩

def Finds (d u c w : Nat) := ∀ (g : Nat → Nat → Prop) (k : Nat), Gap d g k →
    (∀ t ≤ c, ¬On 12 d w g (12*k+(u+t))) ∧
    ∀ j < k, ∀ t, Tick c t → On 12 d w g (12*j+(u+t))

def Enough (d u c w : Nat) :=
  d ≤ u ∧ u+c < 12 ∧ u+c+2 < w ∧ w+d ≤ 12+u

theorem finds (h : Enough d u c w) : Finds d u c w := by
  intro g k miss
  unfold Enough at h
  constructor
  · intro t lo
    rw [sample (by omega) (by omega) (by omega) (by omega)]
    exact miss.1
  intro j lo t time
  obtain ⟨a,m,s⟩ := miss.2 j lo
  obtain ⟨_,_,_⟩ := time
  exact ⟨j,a,m,s,by omega,by omega⟩

theorem needs (h : Finds d u c w) : Enough d u c w := by
  have r : Gap d (one 0 d) 1 := by
    simp [Gap,Present,one]
  have v : Gap d (one 0 0) 1 := by
    simp [Gap,Present,one]
  have a : Gap d (one 1 0) 0 := by
    simp [Gap,Present,one]
  have lower := (h _ _ r).2 0 (by omega) _ first
  have upper := (h _ _ v).2 0 (by omega) _ last
  have early := (h _ _ a).1 c (by omega)
  have late := (h _ _ r).1 0 (by omega)
  simp [On,one] at lower upper early late
  unfold Enough
  omega

theorem reach : (∃ u w, Finds d u c w) ↔ d+c ≤ 9 := by
  constructor
  · rintro ⟨u,w,h⟩
    have a := needs h
    unfold Enough at a
    omega
  exact fun _ => ⟨d,12,finds (by unfold Enough; omega)⟩

theorem weaker : Finds 6 11 0 17 ∧ ¬Exact 6 11 0 17 := by
  exact ⟨finds (by unfold Enough; decide),fun h => (by unfold Fits; decide : ¬Fits 6 11 0 17) (necessary h)⟩

end Pinwheel.Collective.Flow.Return
