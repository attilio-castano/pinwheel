import Pinwheel.Collective.FlowDateCorner

/-! Charge the exact extra time an arbitrary table needs beyond stage alignment. -/
namespace Pinwheel.Collective.Flow.Date

variable {X : Type} {m n k j : Nat} {v l r : List (X → Nat)}
  {x y z : X} {u w f g : X → Nat} {a b : X → Prop}
  {ok : List (X → Nat) → Prop}

def shifted (d : Nat) (f : X → Nat) (x : X) := d + f x

def Enough (v : List (X → Nat)) (f : X → Nat) (d : Nat) :=
  ∀ x y, f x ≠ f y → ∃ g ∈ v, g x ≠ g y ∧ min (g x) (g y) ≤ d + min (f x) (f y)

variable {d : Nat}

theorem different (e : ¬Agree v x y k) :
    ∃ f ∈ v, f x ≠ f y ∧ min (f x) (f y) ≤ k := by
  apply Classical.byContradiction
  intro n
  apply e
  intro f g j m
  by_cases y0 : f x = f y
  · rw [y0]
  have t : k < min (f x) (f y) := Nat.lt_of_not_le (fun z => n ⟨f,g,y0,z⟩)
  omega

theorem tooLate (e : Agree v x y k) (u : f ∈ v) (n : f x ≠ f y) :
    k < min (f x) (f y) := by
  have a : k < f x := Nat.lt_of_not_le (fun m => n ((e f u _ m).mp rfl).symm)
  have b : k < f y := Nat.lt_of_not_le (fun m => n ((e f u _ m).mpr rfl))
  omega

theorem delay : Causal v (shifted d f) ↔ Enough v f d := by
  constructor
  · intro e x y n
    apply different
    intro h
    by_cases a : f x ≤ f y
    · rw [Nat.min_eq_left a] at h
      exact n (Nat.add_left_cancel (e _ _ h).symm)
    rw [Nat.min_eq_right (by omega : f y ≤ f x)] at h
    exact n (Nat.add_left_cancel (e _ _ h.symm))
  intro e x y h
  by_cases a : f x = f y
  · simp [shifted,a]
  obtain ⟨g,m,b,t⟩ := e x y a
  have z := tooLate h m b
  unfold shifted at z; omega

theorem wait (lim : ∀ x, f x ≤ n) :
    Term (d+n+1) v (shifted d f) ↔ Enough v f d := by
  exact (complete (n:=d+n) (f:=shifted d f) (fun x => Nat.add_le_add_left (lim x) d)).trans delay

theorem anyTable (lim : ∀ x, f x ≤ n) (small : ∀ g ∈ v, ∀ x, g x ≤ m+1)
    (sep : ∀ x y, (∀ g ∈ v, g x = g y) → f x = f y) :
    Term (m+n+1) v (shifted m f) := by
  apply (wait lim).mpr
  intro x y e
  apply Classical.byContradiction
  intro h
  apply e (sep x y _)
  intro g t
  have a := small g t x
  have b := small g t y
  exact Classical.byContradiction (fun n => h ⟨g,t,n,by omega⟩)

theorem needDelay :
    Term (d+1+1) [fun b : Bool => m + b.toNat] (shifted d Bool.toNat) ↔ m ≤ d := by
  rw [wait (n:=1) (fun b => by cases b <;> decide)]
  constructor
  · intro u
    obtain ⟨g,h,e,z⟩ := u false true (by decide)
    obtain rfl := List.mem_singleton.mp h
    simpa using z
  intro u x y n
  refine ⟨_,List.mem_cons_self,?_,?_⟩
  · exact fun t => n (Nat.add_left_cancel t)
  omega

end Pinwheel.Collective.Flow.Date
