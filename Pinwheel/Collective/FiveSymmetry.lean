import Pinwheel.Collective.FiveProgress

/-! Only the names of the requests change between steps. Reindex both
the singleton and its complementary pair by the same permutation. -/
namespace Pinwheel.Collective.Five

open Colors

variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}

def perm (r : Fin 6) : Slot → Slot :=
  match r.val with
  | 0 => trio 0 1 2
  | 1 => trio 0 2 1
  | 2 => trio 1 0 2
  | 3 => trio 1 2 0
  | 4 => trio 2 0 1
  | _ => trio 2 1 0

def renameTest (r : Fin 6) : Test → Test
  | .low => .low
  | .ask a => .ask (fun i => a (perm r i))

def reorder {α : Type} (r : Fin 6) (f : View α) : View α :=
  fun s i => f s (i.map (perm r))

def rename (r : Fin 6) (x : State) : State :=
  ⟨reorder r x.atSlot,x.spent⟩

theorem expand {α : Type} (a : Slot → α) : a = trio (a 0) (a 1) (a 2) := by
  funext i
  rcases three i with rfl | rfl | rfl <;> rfl

theorem relabel (r : Fin 6) (g : Test) (s i) :
    level (renameTest r g) s i = reorder r (level g) s i := by
  cases g
  · rfl
  rename_i a
  rw [expand a]
  generalize a 0 = b, a 1 = c, a 2 = d
  cases i
  · revert r s b c d
    decide +kernel
  rename_i j
  revert r s j b c d
  decide +kernel

theorem relabelWord (r : Fin 6) (w : List Test) (s i) :
    trace (w.map (renameTest r)) s i = reorder r (trace w) s i := by
  simp [trace,reorder,List.map_map,Function.comp_def,relabel]

theorem Threat.renameAll (r : Fin 6) (h : Threat p x w q) :
    Threat p (rename r x) (w.map (renameTest r)) (reorder r q) := by
  refine ⟨?_,fun i => h.eqHigh (perm r i),fun i => h.eqLow (perm r i),h.gap⟩
  intro s i
  rw [relabelWord]
  exact h.runs s _

structure Closed (p : Machine) (c : State → Prop) : Prop where
  start : c initial
  safe : ∀ x, c x → ¬terminal x
  edge : ∀ x, c x → ∀ g, eligible p x g → ∃ r, c (rename r (change p x g))

open Feedback Feedback.Index Feedback.Rate

variable {c : State → Prop}

theorem Closed.noThreat (cover : Closed p c) (ok : Sound p)
    (mem : c x) (bad : Threat p x w q) : False := by
  generalize size : w.length = n
  induction n generalizing x w q
  · have : w = [] := List.eq_nil_of_length_eq_zero size
    subst w
    exact cover.safe _ mem (halt ok bad)
  rename_i n ih
  cases w
  · simp at size
  rename_i g w
  obtain ⟨allowed,rest⟩ := progress ok bad
  obtain ⟨r,h⟩ := cover.edge _ mem _ allowed
  exact ih h (rest.renameAll r) (by simpa using size)

theorem Closed.excludes {a : Atlas} (cover : Closed p c) (ok : Sound p)
    (rows : a.Verified) (fit : Matches p a) (root : OrderPrice.Key a wide 0) :
    Excludes := by
  intro w l h ex
  apply Nat.le_of_not_lt
  intro small
  have start := (fit ⟨0,root.1⟩).2.1 (List.isPerm_iff.mpr root.2.symm)
  apply cover.noThreat ok cover.start (w := w) (q := fun s _ => if s then h else l)
  refine ⟨?_,?_,?_,?_⟩
  · intro s i
    have run := lift rows fit root (ex s i).1
    rw [start,(ex s i).2] at run
    exact run
  · simp [initial,ok.same]
  · simp [initial,ok.same]
  right
  simp [initial,ok.same]
  omega

end Pinwheel.Collective.Five
