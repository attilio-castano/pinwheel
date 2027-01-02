import Pinwheel.Collective.Remoteness

/-! Count the ones on one wire. Its complete trajectory, even after
the observation window ends, can be recovered from this number alone. -/
namespace Pinwheel.Collective.Remoteness

variable {V : Type} {t i j k n m : Nat} {v w : V}
variable {F : Bits V → Bits V}

inductive Label where
  | off
  | alternating
  | fixed (d : Nat)
  deriving DecidableEq, Repr

def odd (t : Nat) := decide (t%2 = 1)

def Label.bit : Label → Nat → Bool
  | .off, _ => false
  | .alternating, t => odd t
  | .fixed d, t => odd (min t (d+1))

def Label.code (n : Nat) : Label → Nat
  | .off => 0
  | .alternating => (n+1)/2
  | .fixed d => if d%2 = 0 then n-d/2 else (d+1)/2

def decode (n h : Nat) :=
  if h = 0 then Label.off
  else if h = (n+1)/2 then .alternating
  else if h < (n+1)/2 then .fixed (2*h-1)
  else .fixed (2*(n-h))

def Label.fits (n : Nat) : Label → Prop
  | .off => True
  | .alternating => 0 < n
  | .fixed d => d+1 < n

inductive Mode (F : Bits V → Bits V) (v : V) : Label → Prop
  | off (no : run F 1 v = false) : Mode F v .off
  | alternating (yes : run F 1 v) (keep : ∀ t, ¬Changes F v t) : Mode F v .alternating
  | fixed {t : Nat} (c : Changes F v t) : Mode F v (.fixed t)

variable {a b : Label}

theorem Label.read (fit : a.fits n) : decode n (a.code n) = a := by
  cases a
  · rfl
  · simp only [fits] at fit; simp [code, decode, show (n+1)/2 ≠ 0 by omega]
  rename_i d; simp only [fits] at fit
  by_cases even : d%2 = 0
  · simp [code, decode, even, show n-d/2 ≠ 0 by omega,
    show n-d/2 ≠ (n+1)/2 by omega, show ¬n-d/2 < (n+1)/2 by omega]; omega
  simp [code, decode, even, show (d+1)/2 ≠ 0 by omega,
    show (d+1)/2 ≠ (n+1)/2 by omega, show (d+1)/2 < (n+1)/2 by omega]; omega

theorem code_onto (le : i ≤ n) : (decode n i).fits n ∧ (decode n i).code n = i := by
  unfold decode; split
  · simp_all [Label.fits, Label.code]
  split
  · simp only [Label.fits, Label.code]; omega
  split
  · simp only [Label.fits, Label.code]; split <;> omega
  simp only [Label.fits, Label.code]; split <;> omega

theorem mode (F : Bits V → Bits V) (v) : ∃ a, Mode F v a := by
  cases yes : run F 1 v
  · exact ⟨_, .off yes⟩
  by_cases hit : ∃ t, Changes F v t
  · obtain ⟨_, c⟩ := hit; exact ⟨_, .fixed c⟩
  exact ⟨_, .alternating yes (fun _ c => hit ⟨_,c⟩)⟩

theorem Mode.limit {f : Bits (Fin m) → Bits (Fin m)} {x : Fin m}
    (status : Mode f x a) (anti : Reverses f) (enough : m < n) : a.fits n := by
  cases status
  · trivial
  · exact show 0 < n by omega
  rename_i t c; have := c.bound anti; exact show t+1 < n by omega

theorem Mode.trace (status : Mode F v a) (anti : Reverses F) (i : Nat) :
    run F i v = a.bit i := by
  cases status
  · rename_i no; exact anti.after (t := 0) no.symm (Nat.zero_le _)
  · rename_i yes keep
    induction i using Nat.strongRecOn
    rename_i i ih; cases i
    · rfl
    rename_i i; cases i
    · exact yes
    rename_i i
    have eq : run F i v = run F (i+2) v := by apply Classical.byContradiction; exact keep i
    rw [← eq, ih i (by omega)]
    simp [Label.bit,odd]; omega
  rename_i t c
  by_cases le : i ≤ t+1
  · rw [c.alternates anti le, Label.bit, Nat.min_eq_left le]; rfl
  rw [c.final anti (by omega), Label.bit, Nat.min_eq_right (by omega)]; simp [odd]; omega

theorem Hits.initial (wave : ∀ i, i ≤ n → run F i v = odd i) :
    Hits F v n = (n+1)/2 := by
  induction n
  · rfl
  rename_i n ih; rw [Hits, ih (fun i le => wave i (by omega)), wave _ (Nat.le_refl _)]
  unfold odd; by_cases h : (n+1)%2 = 1 <;> simp [h] <;> omega

theorem Changes.total (c : Changes F v t) (anti : Reverses F) (lo : t+1 ≤ n) :
    Hits F v n = (Label.fixed t).code n := by
  induction lo
  · rw [Hits.initial (fun i le => c.alternates anti le), Label.code]; split <;> omega
  rename_i n hi ih; change t+1 ≤ n at hi; rw [Hits, ih, c.final anti (by omega)]
  by_cases even : t%2 = 0 <;> simp [Label.code,even] <;> omega

end Pinwheel.Collective.Remoteness
