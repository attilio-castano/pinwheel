import Pinwheel.Collective.FlowDateMask

/-! Three rows force a temporary date above the entire answer range. -/
namespace Pinwheel.Collective.Flow.Date

inductive Row where
  | middle | left | right
  deriving DecidableEq

open Date.Row
variable {k m : Nat} {x y : Row} {f : Row → Nat}
    {l : List (Row → Nat)} {ok : List (Row → Nat) → Prop}

def mark (k : Nat) (r x : Row) := if x = r then k else k+1
def inputs (k : Nat) := [mark k left, mark k right]
def close (k : Nat) (l : List (Row → Nat)) := ∀ x, gate l x ≤ k+1
def coupled (f : Row → Nat) := f middle = f left ∨ f middle = f right

structure Narrow (k : Nat) (f : Row → Nat) : Prop where
  early : ∀ x y, f x < k → f y = f x
  limit : ∀ x, f x ≤ k+1
  equal : coupled f

theorem stable (h : Built ok (inputs k) f) (t : f x < k) : f y = f x := by
  apply h.causal
  intro g e j m
  have u (x : Row) : k ≤ g x := by
    simp [inputs] at e
    rcases e with rfl|rfl <;> unfold mark <;> split <;> omega
  have a := u x; have b := u y; omega

theorem range (e : f ∈ inputs k) : Narrow k f := by
  simp [inputs] at e
  rcases e with rfl|rfl <;> constructor
  all_goals simp [coupled,mark]
  all_goals grind

theorem Narrow.straddle (h : Narrow k f) (a : f x ≠ f y) : f x = k ∨ f x = k+1 := by
  have y : k ≤ f x := Nat.le_of_not_lt (fun e => a (h.early x y e).symm)
  have b := h.limit x; omega

theorem touches (e : f ∈ l) (x : Row) : gate l x ≠ f x := by
  intro b
  apply avoids (l:=answers l x)
  exact answer.mpr ⟨_,e,b.symm⟩

theorem covered (b : k < gate l x) : ∃ g ∈ l, g x = k := by
  exact answer.mp (prior b)

theorem narrow (e : ∀ l, ok l → close k l) (h : Built ok (inputs k) f) : Narrow k f := by
  induction h
  · exact range ‹_›
  rename_i l b p ih
  have n := e l b
  have z (x y : Row) (t : gate l x < k) : gate l y = gate l x := stable (.apply b p) t
  refine ⟨z,n,?_⟩
  apply Classical.byContradiction
  intro h
  have u : gate l middle ≠ gate l left := fun a => h (Or.inl a)
  have v : gate l middle ≠ gate l right := fun a => h (Or.inr a)
  have m0 := n middle; have m1 := n left; have m2 := n right
  have q : k ≤ gate l middle := Nat.le_of_not_lt (fun t => u (z _ _ t).symm)
  have r : k ≤ gate l left := Nat.le_of_not_lt (fun t => u (z _ _ t))
  have s : k ≤ gate l right := Nat.le_of_not_lt (fun t => v (z _ _ t))
  by_cases c : k < gate l middle
  · obtain ⟨g,y,w⟩ := covered c
    have x := (ih g y).equal
    have a := touches y left; have b := touches y right
    unfold coupled at x; omega
  obtain ⟨g,y,w⟩ := covered (by omega : k < gate l left)
  have a := touches y middle; have b := touches y right
  have f := ih g y
  have m := f.equal; unfold coupled at m
  have t := f.straddle (x:=middle) (y:=left) (by omega)
  omega

theorem impossible (e : ∀ l, ok l → close k l) :
    ¬Built ok (inputs k) (mark k middle) := by
  intro h
  have a := (narrow e h).equal
  simp [coupled,mark] at a

theorem high : ¬Built (close k) (inputs k) (mark k middle) := by
  exact impossible (fun _ e => e)

theorem small : ¬Term (k+1) (inputs k) (mark k middle) := by
  apply impossible
  intro l b x
  have y := bound (l:=answers l x)
  rw [answers,List.length_map] at y
  exact Nat.le_trans y b

theorem attainable : Term (k+2) (inputs k) (mark k middle) := by
  apply (complete (n:=k+1) (fun x => by unfold mark; split <;> omega)).mpr
  intro x y e
  have t : k ≤ mark k middle x := by unfold mark; split <;> omega
  have a := e (mark k left) List.mem_cons_self k t
  have b := e (mark k right) (by simp [inputs]) k t
  cases x <;> cases y <;> simp_all [mark]

end Pinwheel.Collective.Flow.Date
