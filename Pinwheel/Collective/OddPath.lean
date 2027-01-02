import Pinwheel.Collective.OddExpansion

/-! Splice three consecutive owners into one place in a cycle.
Each remaining participant reuses its local predicate. Keep track
of the number of terms requiring the seven-way expansion. -/
namespace Pinwheel.Collective.Interaction.Odd

open Triangle

variable {m x y z : M} {r : Nat}

open Blackboard

def cons {α : Type} (a : α) (u : Fin r → α) : Fin (r+1) → α := Fin.cases a u

structure Position (r : Nat) where
  first : M
  tail : Term r M

def Position.term (t : Position r) : Term (r+1) M :=
  cons (dot t.first) t.tail

def pack (p : List (Position r)) : Program (r+1) M := p.map Position.term

def replace (t : Position r) (v : Triple) : Position (r+2) :=
  ⟨v.1, cons (dot v.2.1) (cons (dot v.2.2) t.tail)⟩

def splice (p : List (Position r)) :=
  p.flatMap fun t => (expand t.first).map (replace t)

def invertible (p : List (Position r)) := p.countP fun t => decide (t.first ∈ gl)

variable {t : Position r} {us : Input r M}

theorem prefixHit (d : M → Bool) (tail : Term r M) (x : M) (us : Input r M) :
    hit (cons d tail) (cons x us) = (d x && hit tail us) := by
  rw [Bool.eq_iff_iff]
  simp only [hit, Duration.all, Bool.and_eq_true, decide_eq_true_eq]
  rw [Fin.forall_fin_succ]
  simp [packet, cons]

theorem localize (t : Position r) (l : List Triple) (x y z : M) (us : Input r M) :
    eval (pack (l.map (replace t))) (cons x (cons y (cons z us))) =
      (total l x y z && hit t.tail us) := by
  induction l with
  | nil => simp [pack, total, Triangle.odd]
  | cons v vs ih =>
    simp only [pack, List.map_cons, step, ih, one] at ih ⊢
    simp only [Position.term, replace, prefixHit, test, Bool.and_assoc, Bool.and_xor_distrib_right]

theorem collapse (p : List (Position r)) (x y z : M) (us : Input r M) :
    eval (pack (splice p)) (cons x (cons y (cons z us))) =
      eval (pack p) (cons (mul (mul x y) z) us) := by
  induction p with
  | nil => rfl
  | cons v vs ih =>
    have eq : pack (splice (v::vs)) = pack ((expand v.first).map (replace v)) ++
      pack (splice vs) := by simp [pack, splice]
    rw [eq, sequential, ih, localize, identity]
    rw [show pack (v::vs) = v.term :: pack vs from rfl, step, Position.term, prefixHit]

theorem budget (p : List (Position r)) :
    (splice p).length = 4*p.length+3*invertible p ∧ invertible (splice p) = invertible p := by
  induction p
  · simp [splice, invertible]
  rename_i t ts ih
  rw [show splice (t::ts) = (expand t.first).map (replace t) ++ splice ts from rfl]
  have next : invertible (t::ts) = invertible ts + (decide (t.first ∈ gl)).toNat := by
    simp only [invertible, List.countP_cons]
    cases decide (t.first ∈ gl) <;> simp
  have extra (s : List (Position (r+2))) :
      invertible ((expand t.first).map (replace t) ++ s) =
        (decide (t.first ∈ gl)).toNat + invertible s := by
    rw [invertible, List.countP_append, List.countP_map]
    exact congrArg (· + invertible s) (counts t.first).2
  rw [List.length_append, List.length_map, (counts _).1, ih.1, next, List.length_cons,
    extra, ih.2]
  omega

end Pinwheel.Collective.Interaction.Odd
