import Pinwheel.Collective.Interaction
import Pinwheel.Collective.Conversation

/-! A cut through any one-pass interaction with parity readout.
Each position contributes one Boolean row on one side, independently
of how complicated the local encoders are. -/
namespace Pinwheel.Collective.Interaction

open Blackboard Conversation

variable {r n : Nat} {α : Type}

abbrev Team (r : Nat) := Fin r → Bool

def mix (team : Team r) (x y : Input r α) : Input r α :=
  fun i => if team i then x i else y i

def part (team : Team r) (side : Bool) (t : Term r α) (x : Input r α) : Bool :=
  decide (∀ i, team i = side → t i (x i))

def basis (team : Team r) (p : Program r α) := p.map (part team true)

variable {team : Team r} {p : Program r α}

theorem split (team : Team r) (t : Term r α) (x y : Input r α) :
    hit t (mix team x y) = (part team true t x && part team false t y) := by
  rw [Bool.eq_iff_iff]
  simp only [hit, Duration.all, part, decide_eq_true_eq, Bool.and_eq_true]
  simp only [packet, mix]
  constructor
  · intro all
    exact ⟨fun i eq => by simpa [eq] using all i, fun i eq => by simpa [eq] using all i⟩
  rintro ⟨l, r⟩ i
  cases e : team i <;> simp [*]

theorem spans (team : Team r) (p : Program r α) (y : Input r α) :
    Span (basis team p) (fun x => eval p (mix team x y)) := by
  induction p
  · exact .zero
  rename_i t ts ih
  rw [show basis team (t::ts) = part team true t :: basis team ts from rfl]
  have sub := ih.enlarge (List.subset_cons_of_subset (part team true t) (List.Subset.refl _))
  simp only [step, split]
  cases part team false t y
  · simpa using sub
  simp
  exact Span.sum (Span.row (List.mem_cons_self ..)) sub

theorem cut (p : Program r α) (team : Team r) (xs ys : Fin n → Input r α)
    (answers : ∀ i j, eval p (mix team (xs i) (ys j)) ↔ i = j) : n ≤ p.length := by
  have rank := Span.triangular xs (fun j x => eval p (mix team x (ys j)))
    (fun j => spans team p (ys j)) (fun i => (answers i i).mpr rfl)
    (fun i j yes => Nat.le_of_eq (congrArg Fin.val ((answers i j).mp yes)))
  simpa only [basis, List.length_map] using rank

/-- Each of n assignments has one local label per owner.
A table accepts or rejects labels. A join accepts an assignment
if all the tables accept. -/
abbrev Labels (r n : Nat) (α : Type) := Fin r → Fin n → α
abbrev Tables (r : Nat) (α : Type) := Input r (α → Bool)

def literal (l : Labels r n α) : Program r (α → Bool) :=
  (List.finRange n).map fun j i x => x (l i j)

def join (l : Labels r n α) (x : Tables r α) :=
  (List.finRange n).countP fun j => decide (∀ i, x i (l i j))

def Covers (l : Labels r n α) (team : Team r) (side : Bool) : Prop :=
  ∀ ⦃x y⦄, (∀ i, team i = side → l i x = l i y) → x = y

def unit [DecidableEq α] (l : Labels r n α) (x : Fin n) : Tables r α :=
  fun i y => decide (y = l i x)

theorem direct (l : Labels r n α) (x : Tables r α) :
    (literal l).length = n ∧ Duration.count (wire (literal l) x) = join l x := by
  constructor
  · simp [literal]
  rw [Duration.count, wire, literal, List.countP_map, List.countP_map]
  rfl

theorem optimumUpper (l : Labels r n α) (x : Tables r α) :
    eval (literal l) x = Triangle.odd (join l x) := by
  rw [eval, (direct l x).2]

variable [DecidableEq α] {l : Labels r n α}

theorem isolates (left : Covers l team true) (right : Covers l team false)
    (x y z : Fin n) :
    (∀ i, mix team (unit l x) (unit l y) i (l i z)) ↔ z = x ∧ z = y := by
  constructor
  · intro yes
    refine ⟨left ?_, right ?_⟩
    · intro i hi
      simpa [mix, unit, hi] using yes i
    intro i hi
    simpa [mix, unit, hi] using yes i
  rintro ⟨rfl, rfl⟩ i
  simp [mix, unit]

theorem diagonal (left : Covers l team true) (right : Covers l team false) (x y : Fin n) :
    join l (mix team (unit l x) (unit l y)) = if x = y then 1 else 0 := by
  unfold join
  split
  · rename_i eq
    subst y
    have hit : (List.finRange n).count x = 1 := by
      rw [(List.nodup_finRange _).count, if_pos (List.mem_finRange _)]
    rw [← hit, List.count_eq_countP]
    apply List.countP_congr
    intro z _
    rw [decide_eq_true_eq, isolates left right, beq_iff_eq, and_self]
  rename_i ne
  apply List.countP_eq_zero.mpr
  intro z _
  rw [decide_eq_true_eq, isolates left right]
  exact fun h => ne (h.1.symm.trans h.2)

theorem optimal (left : Covers l team true) (right : Covers l team false)
    {prog : Program r (α → Bool)}
    (correct : ∀ x, eval prog x = Triangle.odd (join l x)) : n ≤ prog.length := by
  apply cut prog team (unit l) (unit l)
  intro i j
  rw [correct, diagonal left right]
  by_cases eq : i = j <;> simp [eq, Triangle.odd]

variable {k : Nat}

def schedule (send : Fin r → α → Duration.Word k) : Program r α :=
  (List.finRange k).map fun j i x => send i x j

omit [DecidableEq α] in
theorem streams (send : Fin r → α → Duration.Word k) (x : Input r α) :
    wire (schedule send) x = Duration.columns (k := k) (fun i => send i (x i)) := by
  simp only [wire, schedule, List.finRange, List.map_ofFn, Duration.columns]
  rfl

theorem allEncoders (left : Covers l team true) (right : Covers l team false)
    (send : Fin r → (α → Bool) → Duration.Word k)
    (correct : ∀ x, Triangle.odd (Duration.count (Duration.columns (k := k)
      (fun i => send i (x i)))) = Triangle.odd (join l x)) : n ≤ k := by
  have works (x : Tables r α) : eval (schedule send) x = Triangle.odd (join l x) := by
    rw [eval, streams, correct]
  simpa only [schedule, List.length_map, List.length_finRange] using optimal left right works

end Pinwheel.Collective.Interaction
