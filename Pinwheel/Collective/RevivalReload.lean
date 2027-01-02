import Pinwheel.Collective.RevivalMask

/-! Run the last two stages of the pipeline while other singleton inputs are still being erased. -/
namespace Pinwheel.Collective.Revival

open Inhibit

variable {ι : Type} {g xs ys : List ι} {x y i j : ι} {u : Command ι}
  {s : States ι} {w v : List (Command ι)} {f : ι → ι} {enable : Bool}
  [DecidableEq ι] {a b c : Option ι}

theorem inert (hx : x ∈ g) (safe : enable = false ∨ f x = x ∨ f x ∉ xs)
    (a b : Option ι) : run g (hot x) (schedule f enable a b xs) = hot x := by
  induction xs generalizing a b
  · simp [schedule,run,flush hx]
  rename_i y ys ih
  have skip : ¬(enable = true ∧ f x ≠ x ∧ some y = some (f x) ∧ a ≠ some x) := by
    simp only [List.mem_cons] at safe; grind
  rw [schedule,run,singleton hx,if_neg skip]
  exact ih (by simp only [List.mem_cons] at safe; grind) _ _

theorem restore (hy : y ∈ g) (safe : f y ∉ xs.tail) (b : Option ι) :
    run g full (schedule f true (some y) b xs) = hot y := by
  cases xs
  · simp [schedule,run,reload hy,flush hy]
  · rw [schedule,run,reload hy]
    exact inert hy (.inr (.inr safe)) _ _

theorem rise (hy : y ∈ g) (safe : f y ∉ xs.tail) (a : Option ι) :
    run g empty (schedule f true a (some y) xs) = hot y := by
  cases xs
  · simp [schedule,run,lose,reload hy]
  · rw [schedule,run,lose]
    apply restore hy
    exact fun h => safe (List.mem_of_mem_tail h)

theorem route (hx : x ∈ g) (hy : f x ∈ g) (moving : f x ≠ x) (target : f x ∈ ys)
    (ok : Ordered f ys) (now : a ≠ some x) (soon : b = some x → f x ∉ ys.tail) :
    run g (hot x) (schedule f true a b ys) = hot (f x) := by
  induction ys generalizing a b
  · simp at target
  rename_i y ys ih
  obtain ⟨good,rest⟩ := ok
  rw [schedule,run,singleton hx]
  by_cases eq : y = f x
  · subst y
    rw [if_pos ⟨rfl,moving,rfl,now⟩]
    exact rise hy good b
  · rw [if_neg (by simp [eq])]
    have mem := (List.mem_cons.mp target).resolve_left (Ne.symm eq)
    apply ih mem rest
    · exact fun h => soon h mem
    · intro h
      exact Option.some.inj h ▸ good

end Pinwheel.Collective.Revival
