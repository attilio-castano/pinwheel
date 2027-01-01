import Pinwheel.Collective.FlowRowCount

/-! A bijection flips a given bit in each direction equally often.
Distance to either choice of sign adds subadditively. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {i j d : Fin n} {f h : SetOf n → SetOf n} {x y : SetOf n}
  {p q r : SetOf n → Bool} {l : List (SetOf n)} {b a : Bool}

def rise (f : SetOf n → SetOf n) (i : Fin n) (x : SetOf n) := !x i && f x i
def loss (f : SetOf n → SetOf n) (i : Fin n) (x : SetOf n) := x i && !f x i

def distance (i : Fin n) (f : SetOf n → SetOf n) (b : Bool) :=
  count fun x => f x i != (x i ^^ b)

def flip (i : Fin n) (b : Bool) (x : SetOf n) : SetOf n :=
  fun k => x k ^^ (b && solo i k)

theorem balanced (u : Function.Injective f) : count (rise f i) = count (loss f i) := by
  let both := fun x : SetOf n => x i && f x i
  have a : count (rise f i) + count both = count (fun x => f x i) := by
    apply plus
    intro x
    unfold rise both
    cases x i <;> cases f x i <;> rfl
  have l : count (loss f i) + count both = count (fun x : SetOf n => x i) := by
    apply plus
    intro x
    unfold loss both
    cases x i <;> cases f x i <;> rfl
  have e : count (fun x => f x i) = count (fun x => x i) := recount (p:=fun x => x i) u
  omega

theorem toggles (i : Fin n) (b : Bool) : Function.Injective (flip i b) := by
  intro x y e
  funext k
  have a := congrFun e k
  simp [flip] at a
  grind

theorem twice (u : Function.Injective f) :
    distance i f b = 2*count (fun x => !x i && (f x i != b)) := by
  have e := balanced (i:=i) ((toggles i b).comp u)
  rw [distance,Nat.two_mul]
  have v : rise (flip i b ∘ f) i = (fun x => !x i && (f x i != b)) := by
    funext k
    simp [flip,rise,solo]
  rw [←v]
  rw (occs:=.pos [2]) [e]
  symm
  apply plus
  intro x
  simp [rise,loss,flip,solo]
  cases x i <;> cases f x i <;> cases b <;> rfl

theorem triangle (u : Function.Injective f) :
    distance i (h ∘ f) (a ^^ b) ≤ distance i f a + distance i h b := by
  unfold distance
  rw [←recount (p:=fun x => h x i != (x i ^^ b)) u]
  apply covers
  intro x
  simp only [Function.comp_apply]
  cases x i <;> cases f x i <;> cases h (f x) i <;> cases a <;> cases b <;> decide +kernel

theorem half (j i : Fin n) (b : Bool) :
    2*distance i (controlled j i) b = 2^n := by
  let test := fun x => controlled j i x i != (x i ^^ b)
  have e : count test + count (test ∘ flip j true) = count (fun _ : SetOf n => true) := by
    apply plus
    intro x
    simp [test,controlled,flip,solo]
    cases x j <;> cases x i <;> cases b <;> cases (i == j) <;> rfl
  rw [recount (toggles j true)] at e
  rw [Nat.two_mul,distance,e]
  rw [count,List.filter_eq_self.mpr (by simp),Colors.size]

end Pinwheel.Collective.Flow.Four
