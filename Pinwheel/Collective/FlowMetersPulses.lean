import Pinwheel.Collective.FlowMetersDates

/-! A set of equal pulses with bounded, independent start offsets. -/
namespace Pinwheel.Collective.Flow.Line

variable {p w d k t n : Nat} {f g : Nat → Nat → Prop}

def On (p d w : Nat) (f : Nat → Nat → Prop) (t : Nat) :=
  ∃ j a, f j a ∧ a ≤ d ∧ p*j + a ≤ t ∧ t < p*j + a + w

def Present (d : Nat) (f : Nat → Nat → Prop) (j : Nat) := ∃ a, f j a ∧ a ≤ d

def All (n d : Nat) (f : Nat → Nat → Prop) := ∀ j ≤ n, Present d f j

def Continuous (n p d w : Nat) (f : Nat → Nat → Prop) :=
  ∀ t, d ≤ t → t < p*(n+1) → On p d w f t

theorem sample {u : Nat} (d0 : d ≤ u) (j0 : u < p)
    (w0 : u < w) (w1 : w+d ≤ p+u) :
    On p d w f (p*k+u) ↔ Present d f k := by
  constructor
  · rintro ⟨j,a,m,e,c,b⟩
    have eq : j = k := by
      rcases Nat.lt_trichotomy j k with x|x|x
      · have h := Nat.mul_le_mul_left p x; rw [Nat.mul_succ] at h; omega
      · exact x
      have h := Nat.mul_le_mul_left p x; rw [Nat.mul_succ] at h; omega
    exact ⟨a,eq ▸ m,e⟩
  rintro ⟨a,m,e⟩
  exact ⟨k,a,m,e,by omega,by omega⟩

theorem during (u : d < p) (w0 : p+d ≤ w)
    (h : All n d f) (a : d ≤ t) (b : t < p*(n+1)) : On p d w f t := by
  have v : 0 < p := by omega
  have lo := Nat.mul_div_le (t-d) p
  have hi := Nat.lt_mul_div_succ (t-d) v
  rw [Nat.mul_succ] at hi
  have e : (t-d)/p ≤ n := by
    have y := (Nat.div_lt_iff_lt_mul (x:=t-d) v (y:=n+1)).mpr (by rw [Nat.mul_comm]; omega)
    omega
  obtain ⟨j,m,r⟩ := h _ e
  exact ⟨_,j,m,r,by omega,by omega⟩

theorem continuous (u : d < p) (w0 : p+d ≤ w) (w1 : w+d < 2*p) :
    Continuous n p d w f ↔ All n d f := by
  refine ⟨?_,fun h _ => during u w0 h⟩
  intro h j m
  apply (sample (p:=p) (u:=p-1) (k:=j) (by omega : d ≤ p-1) (by omega) (by omega : p-1 < w) (by omega)).mp
  have z := Nat.mul_le_mul_left p m
  rw [Continuous,Nat.mul_succ] at h
  exact h _ (by omega) (by omega)

end Pinwheel.Collective.Flow.Line
