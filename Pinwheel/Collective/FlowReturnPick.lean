import Pinwheel.Collective.FlowReturnWindow

/-! Read either presence or absence, from any origin, with a separate lag on each pair. -/
namespace Pinwheel.Collective.Flow.Return

open Line

variable {d u c b w x j k n t a : Nat} {g : Nat → Nat → Prop}
variable {hit : Bool} {lag : Nat → Nat}

/-- True asks for the first occupied date. False asks for the first missing date. -/
def sense (hit : Bool) (low : Prop) := if hit then low else ¬low

structure Pick (hit : Bool) (d n : Nat) (g : Nat → Nat → Prop) (k : Nat) : Prop where
  here : sense hit (Present d g (n+k))
  before : ∀ j < k, ¬sense hit (Present d g (n+j))

structure Reads (hit : Bool) (d n u c w : Nat) (g : Nat → Nat → Prop) (k : Nat) : Prop where
  here : ∀ t ≤ c, sense hit (On 12 d w g (12*(n+k)+(u+t)))
  before : ∀ j < k, ∀ t, Tick c t → ¬sense hit (On 12 d w g (12*(n+j)+(u+t)))

def strobe (lag : Nat → Nat) (t : Nat) :=
  ∃ j, t = 12*j+lag j ∨ t = 12*j+(lag j+2)

def meet (hit : Bool) (d n u w : Nat) (g : Nat → Nat → Prop) (lag : Nat → Nat) (t : Nat) :=
  strobe lag t ∧ sense hit (On 12 d w g (12*n+u+t))

theorem Pick.read (p : Pick hit d n g k) (e : Exact d u c w) :
    Reads hit d n u c w g k := by
  constructor
  · intro t a
    unfold sense
    rw [e _ _ _ ⟨_,a,Or.inl rfl⟩]
    exact p.here
  intro j b t time
  unfold sense
  rw [e _ _ _ time]
  exact p.before j b

theorem Pick.gap (p : Pick false d n g k) (e : Enough d u c w) :
    Reads false d n u c w g k := by
  unfold Enough at e
  constructor
  · intro t a
    simp only [sense, Bool.false_eq_true,↓reduceIte]
    rw [sample (by omega) (by omega) (by omega) (by omega)]
    exact p.here
  intro j b t time
  have y := p.before j b
  simp [sense] at y ⊢
  obtain ⟨a,m,s⟩ := y
  obtain ⟨_,_,_⟩ := time
  exact ⟨n+j,a,m,s,by omega,by omega⟩

theorem Reads.first (h : Reads hit d n u c w g k)
    (l : ∀ j, lag j ≤ c) (small : c < 12) :
    Least (meet hit d n u w g lag) (12*k+lag k) := by
  constructor
  · refine ⟨⟨k,Or.inl rfl⟩,?_⟩
    rw [show 12*n+u+(12*k+lag k)=12*(n+k)+(u+lag k) by omega]
    exact h.here _ (l k)
  rintro t e ⟨⟨j,hj⟩,v⟩
  have jk : j < k := by
    have := l k
    by_cases a : j=k
    · subst j; omega
    omega
  have r : ∃ a, Tick c a ∧ t=12*j+a := by
    rcases hj with rfl|rfl
    · exact ⟨_,⟨_,l j,Or.inl rfl⟩,rfl⟩
    exact ⟨_,⟨_,l j,Or.inr rfl⟩,rfl⟩
  obtain ⟨a,m,rfl⟩ := r
  apply h.before j jk a m
  rwa [show 12*(n+j)+(u+a)=12*n+u+(12*j+a) by omega]

end Pinwheel.Collective.Flow.Return
