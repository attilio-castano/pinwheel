import Pinwheel.Collective.OrderPrice

/-! Two state-dependent charges travel with an operation. Both
branches pay the same base on each guard. Thus integer differences,
including negative ones, compose without a sign convention on time. -/
namespace Pinwheel.Collective.Feedback

open Rate Weight

structure Fee where
  amount : Bool → Digit → Int

namespace Fee

instance : CoeFun Fee (fun _ => Bool → Digit → Int) := ⟨amount⟩
instance : OfNat Fee 0 := ⟨⟨fun _ _ => 0⟩⟩
instance : Add Fee := ⟨fun x y => ⟨fun s q => x s q + y s q⟩⟩
instance : Neg Fee := ⟨fun x => ⟨fun s q => -x s q⟩⟩
instance : Sub Fee := ⟨fun x y => ⟨fun s q => x s q - y s q⟩⟩

def via (x : Fee) (f : Op) : Fee := ⟨fun s q => x s (f q)⟩
def basis (s : Bool) (q : Digit) : Fee :=
  ⟨fun b i => if b = s ∧ i = q then 1 else 0⟩
def many (n : Nat) (x : Fee) : Fee := ⟨fun s q => (n : Int)*x s q⟩
def sum (x : Fee) (s : Bool) := x s 0 + x s 1 + x s 2 + x s 3 + x s 4
def ofWord (w : Word) : Fee := ⟨fun s q => charge s (phase q) w⟩

@[simp] theorem zero_at (s q) : (0 : Fee) s q = 0 := rfl
@[simp] theorem add_at (x y : Fee) (s q) : (x+y) s q = x s q + y s q := rfl
@[simp] theorem sub_at (x y : Fee) (s q) : (x-y) s q = x s q - y s q := rfl
@[simp] theorem neg_at (x : Fee) (s q) : (-x) s q = -x s q := rfl
@[simp] theorem via_at (x : Fee) (f : Op) (s q) : x.via f s q = x s (f q) := rfl
@[simp] theorem many_at (n : Nat) (x : Fee) (s q) : many n x s q = (n : Int)*x s q := rfl
@[simp] theorem ofWord_at (w : Word) (s q) : ofWord w s q = charge s (phase q) w := rfl

@[ext] theorem ext {x y : Fee} (h : ∀ s q, x s q = y s q) : x = y := by
  cases x
  cases y
  exact congrArg Fee.mk (funext fun s => funext (h s))

end Fee

/-- The base is common to all starting states. The raw costs are
natural numbers even though changes from the base may be signed. -/
def Pays (w : Word) (f : Op) (x : Fee) (base : Bool → Int) :=
  ∀ q, run (phase q) w = phase (f q) ∧
    ∀ s, (charge s (phase q) w : Int) = base s + x s q

/-- One choice usable by any number of owners. The base is also
common to both branches. -/
def Offers (f g : Op) (x y : Fee) : Prop :=
  ∃ l h b, Below l h ∧ Pays l f x b ∧ Pays h g y b

variable {u v : Word} {f g i j : Op} {x y a b : Fee} {k m : Bool → Int}

namespace Pays

theorem seq (one : Pays u f x k) (two : Pays v g y m) :
    Pays (u++v) (g ∘ f) (x + y.via f) (fun s => k s + m s) := by
  intro q
  rw [Feedback.append, (one q).1]
  refine ⟨(two (f q)).1, fun s => ?_⟩
  rw [charge_append, (one q).1, Int.natCast_add, (one q).2, (two (f q)).2]
  simp only [Fee.add_at, Fee.via_at]
  omega

theorem measured (h : ∀ q, run (phase q) u = phase (f q)) :
    Pays u f (Fee.ofWord u) (fun _ => 0) := by
  intro q
  exact ⟨h q, by simp⟩

end Pays

namespace Offers

theorem seq (one : Offers f g x y) (two : Offers i j a b) :
    Offers (i ∘ f) (j ∘ g) (x + a.via f) (y + b.via g) := by
  obtain ⟨l,h,s,ord,lo,hi⟩ := one
  obtain ⟨u,v,t,le,low,high⟩ := two
  exact ⟨_, _, _, ord.seq le, lo.seq low, hi.seq high⟩

theorem pair (one : Offers id id x y) (two : Offers f g a b) :
    Offers f g (x + a) (y + b) := by
  exact one.seq two

theorem annotate (one : Offers id id x y) (two : Offers f g a b)
    {r t : Fee} (lo : ∀ s q, x s q + a s q = r s q)
    (hi : ∀ s q, y s q + b s q = t s q) : Offers f g r t := by
  rw [← show x+a = r from Fee.ext lo, ← show y+b = t from Fee.ext hi]
  exact one.pair two

theorem plain (one : Offers f g 0 0) (two : Offers i j 0 0) :
    Offers (i ∘ f) (j ∘ g) 0 0 := by
  exact one.seq two

theorem empty : Offers id id 0 0 := by
  refine ⟨[],[],fun _ => 0, Below.same [], ?_, ?_⟩
  all_goals exact fun _ => ⟨rfl, fun _ => rfl⟩

theorem both (a : Pays u f x k) : Offers f f x x := by
  exact ⟨u, u, k, Below.same u, a, a⟩

theorem repeated (p : Offers id id x y) (n : Nat) :
    Offers id id (Fee.many n x) (Fee.many n y) := by
  induction n
  · have zero (z : Fee) : Fee.many 0 z = 0 := by ext s q; simp
    rw [zero, zero]
    exact empty
  rename_i n ih
  apply p.annotate ih <;> intro s q <;> simp [Int.add_mul, Int.add_comm]

end Pinwheel.Collective.Feedback.Offers
