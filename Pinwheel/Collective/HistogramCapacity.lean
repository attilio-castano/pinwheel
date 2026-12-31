import Pinwheel.Collective.HistogramCofactor

/-! The square bound is exact. Even allowing arbitrary four prices,
a single 16-bit match budget on each axis rules out 1986 slots. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}

def fullX (k : Int) : Four := ⟨k,0,k-1,0⟩
def fullY (k : Int) : Four := ⟨k-1,k,0,0⟩

def Fits (x : Four) (g : Int) :=
  0 ≤ x.h ∧ 0 ≤ x.b ∧ 0 ≤ x.a ∧ 0 ≤ x.z ∧
    g*x.h ≤ 65535 ∧ g*x.b ≤ 65535 ∧ g*x.a ≤ 65535 ∧ g*x.z ≤ 65535

theorem quiet (s : small g i) (less : g < m) (eq : i = m*k) : k = 0 := by
  unfold small at s
  rcases Int.lt_trichotomy k 0 with a|a|a
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ m by omega)
    omega
  · exact a
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ m by omega)
  omega

theorem extremes (bal : total v = 0) (ok : mass v ≤ g) :
    small g v.h ∧ small g (v.h+v.z) := by
  unfold total at bal
  dsimp [mass,total,positive] at ok
  unfold small
  omega

theorem axes (k : Int) (size : 3 ≤ k) : Box k (fullX k) ∧ Box k (fullY k) := by
  dsimp [Box,InBox,fullX,fullY]
  omega

theorem square (size : 3 ≤ k) (lt : g < limit k) : Unique (fullX k) (fullY k) g := by
  apply Sharp.unique
  rintro v ⟨bal,l,r⟩ fits
  have le := (extremes bal fits).2
  dsimp [dot,fullX,fullY] at l r
  unfold total at bal
  have eq : v.h + v.z = limit k * (v.z-v.h) := by
    unfold limit
    grind
  have d := quiet le lt eq
  have n : v.h = 0 ∧ v.z = 0 := by rw [d,Int.mul_zero] at eq; omega
  simp [n,show k-1 ≠ 0 by omega,show k ≠ 0 by omega,Int.mul_eq_zero] at l r
  exact zero.mpr ⟨n.1,r,l,n.2⟩

theorem optimum (size : 3 ≤ k) :
    (∃ x y, Box k x ∧ Box k y ∧ Unique x y g) ↔ g < limit k := by
  constructor
  · rintro ⟨x,y,p,q,ok⟩
    exact bound size p q ok
  exact fun lt => ⟨_,_,(axes _ size).1,(axes _ size).2,square size lt⟩

theorem narrow (large : 1986 ≤ g) (p : Fits x g) : Box 32 x := by
  have small (v : Int) (pos : 0 ≤ v) (ok : g*v ≤ 65535) : InBox 32 v := by
    have := Int.mul_le_mul_of_nonneg_right large pos
    unfold InBox
    omega
  obtain ⟨h,b,a,z,r,s,t,u⟩ := p
  exact ⟨small _ h r,small _ b s,small _ a t,small _ z u⟩

theorem impossible (l : Fits x g) (r : Fits y g) (ok : Unique x y g) : g ≤ 1985 := by
  apply Classical.byContradiction
  intro no
  have n : 1986 ≤ g := by omega
  have bad : g < 1985 := bound (by decide) (narrow n l) (narrow n r) ok
  omega

end Pinwheel.Collective.Histogram
