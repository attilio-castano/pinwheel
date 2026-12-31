import Pinwheel.Collective.ColorsRows

/-! The two-mask test reduces to one three-sender obstruction.
Senders can offer arbitrary overlapping bundles. -/
namespace Pinwheel.Collective.Five

open Colors

variable {n : Nat} {a b c x y z : Colors.SetOf n} {f : Colors.SetOf n → Bool}

def sub (x y : SetOf n) := ∀ i, x i = true → y i = true

def Increasing (f : SetOf n → Bool) :=
  ∀ x y, sub x y → f x = true → f y = true

def Maximal (f : SetOf n → Bool) (x : SetOf n) :=
  f x = false ∧ ∀ y, sub x y → f y = false → x = y

def Triangle (f : SetOf n → Bool) :=
  ∃ a b c, f a = false ∧ f b = false ∧ f c = false ∧
    f (unite a b) = true ∧ f (unite a c) = true ∧ f (unite b c) = true

def Two (f : SetOf n → Bool) :=
  ∃ a b, ∀ x, f x = (outside a x && outside b x)

theorem sub.trans (p : sub x y) (q : sub y z) : sub x z := by
  exact fun i h => q _ (p i h)

theorem sub.anti (p : sub x y) (q : sub y x) : x = y := by
  exact funext fun i => Bool.eq_iff_iff.mpr ⟨p i,q i⟩

theorem left (x y : SetOf n) : sub x (unite x y) := by
  intro i h
  simp [unite,h]

theorem right (x y : SetOf n) : sub y (unite x y) := by
  intro i h
  simp [unite,h]

theorem subset : outside x y = false ↔ sub y x := by
  rw [Bool.eq_false_iff,ne_eq,catches]
  simp only [More, sub]
  constructor
  · intro h i hi
    cases e : x i
    · exact absurd ⟨i,e,hi⟩ h
    rfl
  rintro s ⟨i,off,on⟩
  exact Bool.noConfusion (off.symm.trans (s _ on))

theorem below (inc : Increasing f) (p : sub x y) (loss : f y = false) : f x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [inc x y p ok] at loss
  contradiction

theorem extendAlong (loss : f x = false) (xs : List (SetOf n)) :
    ∃ y, sub x y ∧ f y = false ∧
      ∀ z ∈ xs, sub y z → f z = false → y = z := by
  induction xs generalizing x
  · exact ⟨x,fun _ h => h,loss,by simp⟩
  rename_i z zs ih
  by_cases more : sub x z ∧ f z = false
  · obtain ⟨y,s,l,r⟩ := ih more.2
    refine ⟨y,more.1.trans s,l,?_⟩
    intro u m h fail
    rcases List.mem_cons.mp m with rfl | inTail
    · exact h.anti s
    exact r _ inTail h fail
  obtain ⟨y,s,l,r⟩ := ih loss
  refine ⟨y,s,l,?_⟩
  intro u m h fail
  rcases List.mem_cons.mp m with rfl | inTail
  · exact absurd ⟨s.trans h,fail⟩ more
  exact r _ inTail h fail

theorem maximal (loss : f x = false) : ∃ y, sub x y ∧ Maximal f y := by
  obtain ⟨y,s,l,r⟩ := extendAlong loss (rows n)
  exact ⟨y,s,l,fun z => r z (enumerate z)⟩

theorem incompatible (p : Maximal f x) (q : Maximal f y) (ne : x ≠ y) :
    f (unite x y) = true := by
  cases e : f (unite x y)
  · exact absurd ((p.2 _ (left x y) e).trans (q.2 _ (right x y) e).symm) ne
  rfl

theorem cover (p : Maximal f a) (q : Maximal f b)
    (distinct : a ≠ b) (none : ¬Triangle f) (r : Maximal f c) : c = a ∨ c = b := by
  by_cases one : c = a
  · exact Or.inl one
  by_cases two : c = b
  · exact Or.inr two
  exact absurd ⟨c,a,b,r.1,p.1,q.1,incompatible r p one,incompatible r q two,
    incompatible p q distinct⟩ none

theorem atMostTwo (loss : f x = false) (none : ¬Triangle f) :
    ∃ a b, Maximal f a ∧ Maximal f b ∧ ∀ y, Maximal f y → y = a ∨ y = b := by
  obtain ⟨a,_,ha⟩ := maximal loss
  by_cases next : ∃ b, Maximal f b ∧ a ≠ b
  · obtain ⟨b,hb,ne⟩ := next
    exact ⟨a,b,ha,hb,fun _ r => cover ha hb ne none r⟩
  refine ⟨a,a,ha,ha,?_⟩
  intro y p
  by_cases eq : y = a
  · exact Or.inl eq
  exact absurd ⟨y,p,Ne.symm eq⟩ next

theorem twoMasks (inc : Increasing f) (loss : f x = false)
    (none : ¬Triangle f) : Two f := by
  obtain ⟨a,b,pa,pb,h⟩ := atMostTwo loss none
  refine ⟨a,b,fun y => ?_⟩
  have test : f y = false ↔ sub y a ∨ sub y b := by
    constructor
    · intro fail
      obtain ⟨c,s,k⟩ := maximal fail
      rcases h c k with rfl | rfl
      · exact Or.inl s
      exact Or.inr s
    rintro (s | s)
    · exact below inc s pa.1
    exact below inc s pb.1
  have e : f y = false ↔ (outside a y && outside b y) = false := by
    rw [test,← subset,← subset]
    cases outside a y <;> cases outside b y <;> decide
  cases h1 : f y <;> cases h2 : (outside a y && outside b y) <;> simp_all

end Pinwheel.Collective.Five
