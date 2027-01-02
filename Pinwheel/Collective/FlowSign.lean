import Pinwheel.Collective.FlowDeviation

/-! A shape condition sufficient for a bounded distance from one sign
of each input bit. Only two exceptional rows can pay for additions. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {i j d : Fin n} {f h : SetOf n → SetOf n} {x y : SetOf n}
  {p q r : SetOf n → Bool} {l : List (SetOf n)} {b a : Bool}

def ordinary (f : SetOf n → SetOf n) (d : Fin n) (x : SetOf n) :=
  x ≠ nobody ∧ f x ≠ opposite (solo d)

structure Pattern (f : SetOf n → SetOf n) (d : Fin n) (b : Bool) : Prop where
  add : ∀ x, ordinary f d x → ∀ j, rise f j x = true → j = d ∧ b = true
  pay : ∀ x, ordinary f d x → b = true → x d = false → f x d = false →
    ∃ j, j ≠ d ∧ loss f j x = true

local instance regDec : DecidableEq (SetOf n) := InPlace.equal

def anomaly (f : SetOf n → SetOf n) (d : Fin n) (x : SetOf n) :=
  decide (x = nobody) || decide (f x = opposite (solo d))

def bill (f : SetOf n → SetOf n) (d j : Fin n) :=
  if j = d then anomaly f d else loss f j

theorem unusual : anomaly f d x = true ↔ ¬ordinary f d x := by
  simp [anomaly,ordinary]
  grind

theorem two (u : Function.Injective f) : count (anomaly f d) ≤ 2 := by
  let p := fun x : SetOf n => decide (x = nobody)
  let q := fun x => decide (f x = opposite (solo d))
  have a : count p ≤ 1 := unique (by simp [p])
  have b : count q ≤ 1 := unique (by simp [q]; grind [Function.Injective])
  have h : count (anomaly f d) ≤ count p + count q := covers (by simp [anomaly,p,q])
  omega

theorem price (u : Function.Injective f) (h : Pattern f d b) (j : Fin n) :
    count (bill f d j) ≤ 2 := by
  rw [bill]
  split
  · exact two u
  rename_i e
  rw [←balanced u]
  have z : count (rise f j) ≤ count (anomaly f d) + count (fun _ : SetOf n => false) := by
    apply covers
    intro x a
    exact Or.inl (unusual.mpr (fun t => e (h.add _ t _ a).1))
  have q : count (fun _ : SetOf n => false) = 0 := by
    rw [count,List.filter_eq_nil_iff.mpr (by simp)]; rfl
  have := two (d:=d) u
  omega

def Near (f : SetOf n → SetOf n) (k : Nat) :=
  ∀ i, ∃ b, distance i f b ≤ 4*n*k

theorem close (u : Function.Injective f) (h : Pattern f d b) : Near f 1 := by
  intro i
  refine ⟨b && solo d i,?_⟩
  rw [twice u]
  suffices q : count (fun x => !x i && (f x i != (b && solo d i))) ≤ n*2 by omega
  apply some_site _ (price u h)
  intro x e
  by_cases a : ordinary f d x
  · have k := h.add x a i
    have z := h.pay x a
    simp [solo] at e
    by_cases l : i = d ∧ b = true
    · obtain ⟨rfl,rfl⟩ := l
      simp at e
      obtain ⟨j,p,m⟩ := z rfl e.1 e.2
      exact ⟨j,by simp [bill,p,m]⟩
    exact False.elim (l (k (by simp [rise]; grind)))
  exact ⟨d,by simp [bill,unusual,a]⟩

theorem Near.trans {k m : Nat} (hf : Near f k) (hh : Near h m) (u : Function.Injective f) :
    Near (h ∘ f) (k+m) := by
  intro i
  obtain ⟨a,l⟩ := hf i
  obtain ⟨b,r⟩ := hh i
  refine ⟨a ^^ b,?_⟩
  rw [Nat.mul_add]
  exact Nat.le_trans (triangle u) (Nat.add_le_add l r)

theorem monotone_near {k : Nat} (u : Function.Injective f)
    (h : ∀ x i, x i = true → f x i = true) : Near f k := by
  intro i
  refine ⟨false,?_⟩
  rw [twice u]
  have v : count (loss f i) = 0 := by
    rw [count,List.filter_eq_nil_iff.mpr (by simp [loss]; grind)]; rfl
  simp only [←balanced u] at v
  simp
  change 2*count (rise f i) ≤ 4*n*k
  omega

end Pinwheel.Collective.Flow.Four
