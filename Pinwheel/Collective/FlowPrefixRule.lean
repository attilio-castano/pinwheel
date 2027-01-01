import Pinwheel.Collective.FlowSweep

/-! A prefix rule follows the input when possible. Its range determines
its entire function, including the effects of permanent requests. -/
namespace Pinwheel.Collective.Flow.Selection

open Admit (Request Graph)

abbrev Rule := Request → Request

variable {f g : Rule} {x y z : Request} {i j : Nat} {b : Bool}

def Before (x y : Request) (j : Nat) := ∀ i, i < j → x i = y i

def InRange (f : Rule) (y : Request) := ∃ x, f x = y

/-- Follow the input whenever its next bit has an extension. -/
def Greedy (f : Rule) := ∀ ⦃x y j⦄, Before (f x) (f y) j → x j = f y j → f x j = x j

def Allows (f : Rule) (y : Request) (j : Nat) (b : Bool) :=
  ∃ x, Before (f x) y j ∧ f x j = b

theorem Before.flip (p : Before x y j) : Before y x j := by
  exact fun i h => (p i h).symm

theorem Before.eq (p : Before x y j) (q : Before y z j) : Before x z j := by
  exact fun i h => (p i h).trans (q i h)

theorem Before.cut (p : Before x y j) (l : i ≤ j) : Before x y i := by
  exact fun k h => p k (Nat.lt_of_lt_of_le h l)

theorem Greedy.takes (p : Greedy f) (a : Allows f (f x) j (x j)) : f x j = x j := by
  obtain ⟨y,k,m⟩ := a
  exact p k.flip m.symm

theorem Greedy.agree (p : Greedy f) (h : Before (f x) (f y) j) (e : x j = y j) :
    f x j = f y j := by
  have a := @p x y j h
  have d := @p y x j h.flip
  cases k : x j <;> cases r : f x j <;> cases s : f y j <;> grind

theorem Greedy.follows (p : Greedy f) (q : ∀ i, i < j → y i = x i ∨ y i = f x i) :
    Before (f y) (f x) j := by
  intro i h
  induction i using Nat.strongRecOn
  rename_i i ih
  have a : Before (f y) (f x) i := fun l v => ih l v (by omega)
  rcases q i h with m|m
  · exact p.agree a m
  exact (p a m).trans m

theorem Greedy.causal (p : Greedy f) (h : Before x y j) : Before (f x) (f y) j := by
  exact p.follows (fun i l => .inl (h i l))

theorem Greedy.fixed (p : Greedy f) (x : Request) : f (f x) = f x := by
  funext i
  exact p.follows (j:=i+1) (fun _ _ => .inr rfl) i (by omega)

theorem Greedy.retract (p : Greedy f) : InRange f y ↔ f y = y := by
  constructor
  · rintro ⟨x,rfl⟩; exact p.fixed x
  exact fun e => ⟨_,e⟩

theorem Greedy.unique (p : Greedy f) (r : Greedy g) : f = g ↔ InRange f = InRange g := by
  refine ⟨fun e => by rw [e],fun e => ?_⟩
  funext x j
  induction j using Nat.strongRecOn
  rename_i j ih
  have a := (p.retract (y:=g x)).mp (by rw [e]; exact ⟨x,rfl⟩)
  have b := (r.retract (y:=f x)).mp (by rw [←e]; exact ⟨x,rfl⟩)
  have k : Before (f x) (g x) j := ih
  have l := @p x (g x) j (by rw [a]; exact k)
  have t := @r x (f x) j (by rw [b]; exact k.flip)
  rw [a] at l
  rw [b] at t
  cases d : x j <;> cases m : f x j <;> cases s : g x j <;> grind

theorem Greedy.plus (p : Greedy f) (r : Greedy g) (c : f ∘ g = g ∘ f) :
    InRange (g ∘ f) y ↔ InRange f y ∧ InRange g y := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨⟨g x,congrFun c x⟩,f x,rfl⟩
  rintro ⟨h,k⟩
  exact ⟨y,by simp [p.retract.mp h,r.retract.mp k]⟩

theorem Greedy.commutes (p : Greedy f) (r : Greedy g) (c : f ∘ g = g ∘ f) :
    Greedy (g ∘ f) := by
  intro x y j h t
  let w : Request := fun i => if i < j then f x i else x i
  have k : Before w (f x) j := fun i l => if_pos l
  have a : Before (f w) (f x) (j+1) := p.follows (fun i _ => by unfold w; split <;> simp)
  have d : Before (g w) (g (f y)) j := (r.causal k).eq h
  have e : g w j = x j := by simpa [w] using r d (show w j = _ by simpa [w] using t)
  have u : Before (g (f w)) (g (f x)) (j+1) := r.causal a
  have z : Before (f (g w)) (f (g y)) j := by
    change Before ((f ∘ g) w) ((f ∘ g) y) j
    rw [c]
    exact (u.cut (by omega)).eq h
  have l : g w j = f (g y) j := e.trans (t.trans (congrFun (congrFun c y) j).symm)
  exact (u j (by omega)).symm.trans ((congrFun (congrFun c w) j).symm.trans ((p z l).trans e))

end Pinwheel.Collective.Flow.Selection
