import Pinwheel.Collective.Retry
import Pinwheel.Collective.Transform

/-! Negative controls. A one-tick hold stays in the classical
monoid. With two ticks the full set of physical phases is too
large to realize a transposition. -/
namespace Pinwheel.Collective.Retry

open Cycle Transform

def shadow (p : Nat) (x : Bool) :=
  if x then [true] else merge p 1 2 ++ [false]

variable {p q : Nat} (large : 4 ≤ p)

include large in
theorem mimic (small : q < p) (x : Bool) :
    tick p 1 q x = Cycle.act p (shadow p x) q := by
  cases x
  · rw [shadow,if_neg (by decide),Cycle.append,merged (by decide) (by omega) small]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [tick,Cycle.act,Cycle.tick]
    grind
  rfl

include large in
theorem holds (w : List Bool) (small : q < p) :
    act p 1 q w = Cycle.act p (w.flatMap (shadow p)) q := by
  induction w generalizing q
  · rfl
  rename_i x w ih
  rw [List.flatMap_cons, Cycle.append,← mimic large small]
  exact ih (by rw [mimic large small]; exact closed _ small)

include large in
theorem tooShort (w : List Bool) (a : act p 1 0 w = 1) (b : act p 1 1 w = 0)
    (c : act p 1 2 w = 2) : False := by
  rw [holds large _ (by omega)] at a b c
  exact noExchange (by decide) (by decide) (by omega) _ a b c

include large in
private theorem onto (le : q < p) : ∃ j, j < p ∧ tick p 2 j true = q := by
  by_cases last : q+1 = p
  · exact ⟨0,by omega,by simp [tick,Cycle.tick]; omega⟩
  exact ⟨q+1,by omega,by simp [tick,Cycle.tick]⟩

include large in
theorem rigid (w : List Bool) (inj : ∀ i j, i < p → j < p →
    act p 2 i w = act p 2 j w → i = j) (small : q < p) :
    act p 2 q w = Cycle.act p w q := by
  induction w generalizing q
  · rfl
  rename_i b w ih
  cases b
  · have := inj 1 3 (by omega) (by omega) rfl
    omega
  apply ih (q := tick p 2 q true)
  · intro i j a b eq
    obtain ⟨x,le,rfl⟩ := onto large a
    obtain ⟨y,lt,rfl⟩ := onto large b
    exact congrArg (fun t => tick p 2 t true) (inj x y le lt eq)
  exact closed [true] small

include large in
theorem noSpare (w : List Bool) (swap : ∀ i, i < p → act p 2 i w = exchange 0 1 i) :
    False := by
  have inj : ∀ i j, i < p → j < p → act p 2 i w = act p 2 j w → i = j := by
    intro i j a b
    rw [swap _ a,swap _ b]
    exact fun eq => (inverse (0 : Nat) 1).injective eq
  have agree (i : Nat) (lt : i < p) : Cycle.act p w i = exchange 0 1 i :=
    (rigid large w inj lt).symm.trans (swap i lt)
  exact noExchange (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by omega) w
    (agree 0 (by omega)) (agree 1 (by omega)) (agree 2 (by omega))

end Pinwheel.Collective.Retry
