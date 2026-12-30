import Pinwheel.Collective.ConceptChain

/-! Saturation with a changing order. Every lap must see every rule,
but it can repeat rules, reorder them or group commuting ones. -/
namespace Pinwheel.Collective.Concept

open Classical

variable {X G : Type} {s t : Subset X}

def Common (r : Nat → Context X G) (h : Nat) (u : Subset X) :=
  ∀ j, j < h → close (r j) u = u

variable {h j : Nat} {rules : Nat → Context X G}

theorem common (r : Nat → Context X G) (h : Nat) (s : Subset X) :
    run r s h = s ↔ Common r h s := by
  constructor
  · intro eq j lt; have sub := run.force r s lt
    rw [eq] at sub
    exact sub.symmEq (close.grows _ _)
  intro each
  induction h
  · rfl
  rename_i h ih
  rw [run,ih (fun j lt => each j (by omega)),each h (by omega)]

structure Lap (good : Subset X → Prop) (f : Subset X → Subset X) : Prop where
  grows : ∀ s, below s (f s)
  mono : ∀ {s t}, below s t → below (f s) (f t)
  fixed : ∀ s, f s = s ↔ good s

variable {good : Subset X → Prop} {f : Nat → Subset X → Subset X}

noncomputable def left (xs : List X) (s : Subset X) :=
  (xs.filter (fun x => decide (¬s x))).length

def loop (f : Nat → Subset X → Subset X) (s : Subset X) : Nat → Subset X
  | 0 => s
  | i+1 => f i (loop f s i)

theorem lap (r : Nat → Context X G) (h : Nat) :
    Lap (Common r h) (fun s => run r s h) := by
  exact ⟨fun s => run.keep r s h,fun {_ _} => run.mono r h,common r h⟩

theorem left.le (xs : List X) (st : below s t) : left xs t ≤ left xs s := by
  unfold left
  induction xs
  · simp
  rename_i a xs ih
  simp only [List.filter_cons,decide_eq_true_eq]
  by_cases on : s a
  · rw [if_neg (not_not.mpr (st a on)),if_neg (not_not.mpr on)]; exact ih
  rw [if_pos on,List.length_cons]
  split <;> first | omega | rw [List.length_cons]; omega

theorem left.lt {xs : List X} {x : X} (st : below s t) (mem : x ∈ xs)
    (on : t x) (off : ¬ s x) : left xs t < left xs s := by
  induction xs
  · simp at mem
  rename_i a xs ih
  have le := left.le xs st
  simp only [left,List.filter_cons,decide_eq_true_eq] at *
  rcases List.mem_cons.mp mem with rfl|rest
  · rw [if_pos off,if_neg (not_not.mpr on),List.length_cons]; omega
  specialize ih rest
  by_cases yes : s a
  · rw [if_neg (not_not.mpr (st a yes)),if_neg (not_not.mpr yes)]; omega
  rw [if_pos yes,List.length_cons]; split <;> first | omega | rw [List.length_cons]; omega

theorem loop.keep (ok : ∀ i, Lap good (f i)) (s : Subset X) (j : Nat) :
    below s (loop f s j) := by
  induction j
  · exact below.rfl _
  rename_i j ih
  exact ih.trans ((ok j).grows _)

theorem loop.below (ok : ∀ i, Lap good (f i)) (st : below s t) (top : good t) (j : Nat) :
    below (loop f s j) t := by
  induction j
  · exact st
  rename_i j ih
  have sub := (ok j).mono ih
  rw [(ok j).fixed t |>.mpr top] at sub
  exact sub

theorem loop.bound {xs : List X} (ok : ∀ i, Lap good (f i)) (all : ∀ x, x ∈ xs)
    (s : Subset X) (j : Nat) : good (loop f s j) ∨ j + left xs (loop f s j) ≤ left xs s := by
  induction j
  · exact Or.inr (by simp [loop])
  rename_i j ih
  rw [loop]
  by_cases stays : f j (loop f s j) = loop f s j
  · rw [stays]; exact Or.inl (((ok j).fixed _).mp stays)
  have small := ih.resolve_left (fun yes => stays (((ok j).fixed _).mpr yes))
  have more := (ok j).grows (loop f s j)
  suffices strict : left xs (f j (loop f s j)) < left xs (loop f s j) by right; omega
  apply byContradiction
  intro no
  apply stays
  apply Concept.below.symmEq _ more
  intro x on
  exact byContradiction fun off => no (left.lt more (all x) on off)

theorem settle {xs : List X} (ok : ∀ i, Lap good (f i)) (all : ∀ x, x ∈ xs)
    (s : Subset X) (steps : left xs s ≤ j) : good (loop f s j) := by
  rcases loop.bound ok all s j with yes|tight
  · exact yes
  apply ((ok j).fixed _).mp
  have more := (ok j).grows (loop f s j)
  apply below.symmEq _ more
  intro x on
  apply byContradiction
  intro off
  have lt := left.lt more (all x) on off
  omega

theorem saturate {xs : List X} (ok : ∀ i, Lap good (f i)) (all : ∀ x, x ∈ xs)
    (s : Subset X) (steps : left xs s ≤ j) :
    loop f s j = fun x => ∀ u, below s u → good u → u x := by
  funext x
  apply propext
  constructor
  · exact fun on _ su ge => loop.below ok su ge j x on
  intro on
  exact on _ (loop.keep ok _ j) (settle ok all s steps)

theorem repeatAll {xs : List X} (all : ∀ x, x ∈ xs) (r : Nat → Context X G) (s : Subset X)
    (steps : left xs s ≤ j) (h : Nat) :
    loop (fun _ t => run r t h) s j = fun x => ∀ u, below s u → Common r h u → u x := by
  exact saturate (fun _ => lap r h) all _ steps

end Pinwheel.Collective.Concept
