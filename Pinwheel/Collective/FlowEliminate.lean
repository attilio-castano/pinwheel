import Pinwheel.Collective.FlowOrder

/-! Eliminate points of a finite transformation, one at a time. A swap
on the output or a collapse on the input leaves a smaller support. -/
namespace Pinwheel.Collective.Flow.InPlace

variable {A : Type} [DecidableEq A] {f : A → A} {a b x : A} {l : List A}

structure Edit (A : Type) where
  a : A
  b : A
  merge : Bool

def swap (a b x : A) := if x = a then b else if x = b then a else x

def put (a : A) (f : A → A) (x : A) := if x = a then a else f x

def edit (x : A) (e : Edit A) :=
  if e.merge then (if x = e.a then e.b else x) else swap e.a e.b x

def restricts (l : List A) (f : A → A) := ∀ x, x ∉ l → f x = x

def reduce (f : A → A) : List A → List (Edit A)
  | [] => []
  | a::l =>
    if f a = a then reduce f l
    else if f a ∈ l then reduce (swap a (f a) ∘ f) l ++ [⟨a,f a,false⟩]
    else ⟨a,f a,true⟩ :: reduce (put a f) l

theorem inverse (a b x : A) : swap a b (swap a b x) = x := by
  unfold swap
  grind

omit [DecidableEq A] in
theorem fixes (h : restricts (a::l) f) (e : f a = a) :
    restricts l f := by
  unfold restricts at *
  grind

theorem tail_swap (h : restricts (a::l) f) (e : f a ∈ l) :
    restricts l (swap a (f a) ∘ f) := by
  intro x m
  unfold restricts at h
  rw [Function.comp_apply,swap]
  grind

theorem tail_put (h : restricts (a::l) f) :
    restricts l (put a f) := by
  unfold restricts put at *
  grind

theorem collapse (h : restricts (a::l) f) (e : f a ≠ a) (m : f a ∉ l) (x : A) :
    put a f (if x = a then f a else x) = f x := by
  have t := h (f a) (by simp [e,m])
  unfold put
  grind

theorem eliminate (h : restricts l f) :
    (reduce f l).foldl edit x = f x := by
  induction l generalizing f x
  · exact (h x (by simp)).symm
  rename_i a l ih
  rw [reduce]
  by_cases e : f a = a
  · rw [if_pos e,ih (fixes h e)]
  rw [if_neg e]
  by_cases m : f a ∈ l
  · rw [if_pos m,List.foldl_append,ih (tail_swap h m)]
    exact inverse a (f a) (f x)
  rw [if_neg m,List.foldl_cons,ih (tail_put h)]
  exact collapse h e m x

theorem budget : (reduce f l).length ≤ l.length := by
  induction l generalizing f
  · simp [reduce]
  rename_i a l ih
  rw [reduce,List.length_cons]
  split
  · exact Nat.le.step (ih (f:=f))
  split
  · rw [List.length_append,List.length_singleton]; exact Nat.succ_le_succ ih
  rw [List.length_cons]; exact Nat.succ_le_succ ih

end Pinwheel.Collective.Flow.InPlace
