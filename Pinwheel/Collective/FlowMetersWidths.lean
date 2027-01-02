import Pinwheel.Collective.FlowMetersPulses

/-! Short pulses can break a good run. Long pulses erase a real missing date. -/
namespace Pinwheel.Collective.Flow.Line

variable {p w d k t n : Nat} {f g : Nat → Nat → Prop}

def Exact (p d w : Nat) := ∀ n f, Continuous n p d w f ↔ All n d f

def sides (d j a : Nat) := (j = 0 ∧ a = d) ∨ (j = 2 ∧ a = 0)
def middle (d j a : Nat) := sides d j a ∨ (j = 1 ∧ a = 0)

theorem short (u : d < p) (b : w < p+d) : ¬Exact p d w := by
  let f (j a : Nat) := (j = 0 ∧ a = 0) ∨ (j = 1 ∧ a = d)
  have y : All 1 d f := by
    intro j e
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl|rfl
    · exact ⟨0,Or.inl ⟨rfl,rfl⟩,by omega⟩
    exact ⟨d,Or.inr ⟨rfl,rfl⟩,by omega⟩
  intro h
  obtain ⟨j,a,m,e,l,r⟩ := (h 1 f).mpr y (p+d-1) (by omega) (by simp;omega)
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at l r <;> omega

theorem hole : ¬ All 2 d (sides d) := by
  intro h
  obtain ⟨j,e,b⟩ := h 1 (by decide)
  simp [sides] at e

theorem covered : All 2 d (middle d) := by
  intro j e
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨d,Or.inl (Or.inl ⟨rfl,rfl⟩),by omega⟩
  · exact ⟨0,Or.inr ⟨rfl,rfl⟩,by omega⟩
  exact ⟨0,Or.inl (Or.inr ⟨rfl,rfl⟩),by omega⟩

theorem hidden (u : d < p) (e : 2*p ≤ w+d) :
    On p d w (middle d) t ↔ On p d w (sides d) t := by
  constructor
  · rintro ⟨j,a,m,b,l,r⟩
    rcases m with m|⟨rfl,rfl⟩
    · exact ⟨_,_,m,b,l,r⟩
    by_cases y : t < p*2
    · exact ⟨0,d,Or.inl ⟨rfl,rfl⟩,by omega,by simp at *; omega,by simp; omega⟩
    exact ⟨2,0,Or.inr ⟨rfl,rfl⟩,by omega,by omega,by simp at *; omega⟩
  rintro ⟨j,a,m,b,l,r⟩
  exact ⟨_,_,Or.inl m,b,l,r⟩

theorem sharp (u : d < p) : Exact p d w ↔ p+d ≤ w ∧ w+d < 2*p := by
  constructor
  · intro h
    have a : p+d ≤ w := Nat.le_of_not_lt (fun e => short u e h)
    refine ⟨a,?_⟩
    apply Nat.lt_of_not_le
    intro e
    have b := (h 2 (middle d)).mpr covered
    exact hole ((h 2 (sides d)).mp (fun _ x y => (hidden u e).mp (b _ x y)))
  exact fun ⟨a,b⟩ _ _ => continuous u a b

theorem possible (u : d < p) : (∃ w, Exact p d w) ↔ 2*d < p := by
  constructor
  · rintro ⟨w,h⟩
    have e := (sharp u).mp h
    omega
  intro h
  exact ⟨p+d,(sharp u).mpr ⟨Nat.le_refl _,by omega⟩⟩

theorem sampled (u : d < p) :
    On p d p f (p*k+(p-1)) ↔ Present d f k := by
  exact sample (by omega) (by omega) (by omega) (by omega)

theorem overlap (u : p ≤ d) :
    ∃ f g, All 1 d f ∧ ¬All 1 d g ∧ ∀ t, On p d w f t ↔ On p d w g t := by
  let g (j a : Nat) := j = 1 ∧ a = 0
  let f (j a : Nat) := g j a ∨ (j = 0 ∧ a = p)
  refine ⟨f,g,?_,?_,?_⟩
  · intro j e
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl|rfl
    · exact ⟨p,Or.inr ⟨rfl,rfl⟩,u⟩
    exact ⟨0,Or.inl ⟨rfl,rfl⟩,by omega⟩
  · intro h
    obtain ⟨a,⟨e,b⟩,t⟩ := h 0 (by omega)
    contradiction
  intro t
  constructor
  · rintro ⟨j,a,m,b,l,r⟩
    rcases m with m|⟨rfl,rfl⟩
    · exact ⟨_,_,m,b,l,r⟩
    exact ⟨1,0,⟨rfl,rfl⟩,by omega,by simpa using l,by simpa using r⟩
  rintro ⟨j,a,m,b,l,r⟩
  exact ⟨_,_,Or.inl m,b,l,r⟩

end Pinwheel.Collective.Flow.Line
