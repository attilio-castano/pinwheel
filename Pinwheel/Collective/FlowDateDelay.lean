import Pinwheel.Collective.FlowDateFirst

/-! A hole inherits delay only from the immediately preceding date. Later pulses need no bound. -/
namespace Pinwheel.Collective.Flow.Line

variable {p w d k t n : Nat} {f g : Nat → Nat → Prop}
variable {a b e z j : Nat}

def Low (p d : Nat) (f : Nat → Nat → Prop) (t : Nat) :=
  ∃ j a, f j a ∧ p*j+a ≤ t ∧ t < p*j+a+(p+d)

def Clear (p d : Nat) (f : Nat → Nat → Prop) (t : Nat) := d ≤ t ∧ ¬Low p d f t
def Last (f : Nat → Nat → Prop) (k z : Nat) :=
  ∀ j a, j+1 = k → f j a → a ≤ z

structure Input (d : Nat) (f : Nat → Nat → Prop) (k : Nat) : Prop where
  missing : ∀ a, ¬f k a
  before : ∀ j < k, ∃ a, f j a
  earlier : ∀ j < k, ∀ a, f j a → a ≤ d

theorem Input.gap (h : Input d f k) : Gap d f k := by
  constructor
  · rintro ⟨a,m,e⟩
    exact h.missing a m
  intro j m
  obtain ⟨a,y⟩ := h.before j m
  exact ⟨_,y,h.earlier _ m _ y⟩

theorem start (u : 2*d < p) (h : Input d f k) (x : Clear p d f t) :
    p*k+d ≤ t := by
  apply early u h.gap
  refine ⟨x.1,?_⟩
  rintro ⟨j,a,m,e,l,r⟩
  exact x.2 ⟨j,a,m,l,r⟩

theorem boundary (u : 2*d < p) (h : Input d f k) (t0 : z ≤ d) :
    Clear p d f (p*k+d+z) ↔ Last f k z := by
  constructor
  · intro c j a e y
    have r := h.earlier j (by omega) _ y
    apply Nat.le_of_not_lt
    intro t
    apply c.2
    rw [←e,Nat.mul_succ]
    exact ⟨j,a,y,by omega,by omega⟩
  refine fun v => ⟨by omega,?_⟩
  rintro ⟨j,a,y,q,b⟩
  have m : j < k := by
    rcases Nat.lt_trichotomy j k with m|m|m
    · exact m
    · exact False.elim (h.missing a (m ▸ y))
    have r := Nat.mul_le_mul_left p m; rw [Nat.mul_succ] at r; omega
  have r := h.earlier j m _ y
  by_cases n : j+1 = k
  · have e := v _ _ n y
    rw [←n,Nat.mul_succ] at b
    omega
  have e := Nat.mul_le_mul_left p (show j+1+1 ≤ k by omega)
  rw [Nat.mul_succ,Nat.mul_succ] at e
  omega

theorem inheritDelay (u : 2*d < p) (h : Input d f k) (t0 : z ≤ d)
    (v : Least (Last f k) z) :
    Least (Clear p d f) (p*k+d+z) := by
  refine ⟨(boundary u h t0).mpr v.1,?_⟩
  intro t b y
  have r := start u h y
  let s := t-(p*k+d)
  have lo : s < z := by unfold s; omega
  apply v.2 s lo
  apply (boundary u h (Nat.le_trans (Nat.le_of_lt lo) t0)).mp
  rwa [show p*k+d+s = t by unfold s; omega]

theorem delay (u : 2*d < p) (h : Input d f k) (m : Last f k b) (l : b ≤ d) :
    ∃ z ≤ b, Least (Clear p d f) (p*k+d+z) ∧ Least (Last f k) z := by
  obtain ⟨z,v⟩ := least m
  have t := v.first m
  exact ⟨z,t,inheritDelay u h (Nat.le_trans t l) v,v⟩

theorem bounded (u : 2*d < p)
    (missing : ∀ a, ¬f k a) (before : ∀ j < k, ∃ a, f j a)
    (wire : ∀ j a, f j a → a ≤ b+e*j+e) (lim : b+e*k ≤ d) :
    ∃ z ≤ b+e*k, Least (Clear p d f) (p*k+d+z) := by
  have t : ∀ j < k, ∀ a, f j a → a ≤ b+e*k := by
    intro j m a y
    have x := Nat.mul_le_mul_left e m
    rw [Nat.mul_succ] at x
    have q := wire j a y
    omega
  have h : Input d f k := ⟨missing,before,fun j m a y => Nat.le_trans (t j m a y) lim⟩
  obtain ⟨z,m,h,_⟩ := delay u h (fun j a q y => t j (by omega) a y) lim
  exact ⟨z,m,h⟩

end Pinwheel.Collective.Flow.Line
