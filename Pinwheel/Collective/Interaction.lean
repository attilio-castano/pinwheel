import Pinwheel.Collective.TriangleMinimum

/-! A term places one local test per owner on the same wire.
A list of terms is a single aligned stream. The host reads
the parity of the excess duration. -/
namespace Pinwheel.Collective.Interaction

open Duration Blackboard
open Triangle (odd odd_next)

variable {α β γ : Type} {r n k : Nat}

abbrev Term (r : Nat) (α : Type) := Fin r → α → Bool
abbrev Program (r : Nat) (α : Type) := List (Term r α)

def packet (t : Term r α) (x : Input r α) : Column r := fun i => t i (x i)

def wire (p : Program r α) (x : Input r α) : List (Column r) := p.map (packet · x)
def localStream (p : Program r α) (i : Fin r) (x : α) := p.map (fun t => t i x)
def busy (p : Program r α) (x : Input r α) := 337+5*p.length+count (wire p x)
def hit (t : Term r α) (x : Input r α) := all (packet t x)
def eval (p : Program r α) (x : Input r α) := odd (count (wire p x))

def both (s t : Term r α) : Term r α := fun i a => s i a && t i a
def combine (p q : Program r α) : Program r α := p.flatMap fun s => q.map (both s)
def pull (f : Fin r → β → α) (p : Program r α) : Program r β :=
  p.map fun t i a => t i (f i a)

variable {p q : Program r α} {x : Input r α} {s t : Term r α}

theorem localOnly (p : Program r α) (i : Fin r) (x : Input r α) :
    (wire p x).map (fun a => a i) = localStream p i (x i) := by
  simp [wire, packet, localStream, List.map_map, Function.comp_def]

theorem length (p : Program r α) (x : Input r α) : (wire p x).length = p.length := by
  simp [wire]

theorem measured {a : Nat} {u : Group r a 0 {}}
    (start : Launch u 91 337 (wire p x)) (i : Fin r) :
    Fell (u.node i) 91 (busy p x) ∧ odd (busy p x - (337+5*p.length)) = eval p x ∧
    337+5*p.length ≤ busy p x ∧ busy p x ≤ 337+6*p.length := by
  have elapsed := start.complete.2 i
  erw [shortest, duration, length] at elapsed
  have bound : count (wire p x) ≤ (wire p x).length := List.countP_le_length
  rw [length] at bound
  unfold busy eval
  refine ⟨by simpa only [Nat.add_assoc] using elapsed, by simp, ?_, ?_⟩ <;> omega

@[simp] theorem empty (x : Input r α) : eval [] x = false := by
  rfl

theorem step (t : Term r α) (p : Program r α) (x : Input r α) :
    eval (t :: p) x = (hit t x ^^ eval p x) := by
  simp only [eval, hit, count, wire, List.map_cons, List.countP_cons]
  cases all (packet t x) <;> simp [odd_next]

theorem sequential (p q : Program r α) (x : Input r α) :
    eval (p ++ q) x = (eval p x ^^ eval q x) := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp [step, ih]

theorem time (p q : Program r α) (x : Input r α) :
    busy (p ++ q) x + 337 = busy p x + busy q x := by
  simp only [busy, wire, count, List.length_append, List.map_append, List.countP_append]
  omega

theorem together (s t : Term r α) (x : Input r α) :
    hit (both s t) x = (hit s x && hit t x) := by
  rw [Bool.eq_iff_iff]
  simp only [hit, all, Bool.and_eq_true, decide_eq_true_eq]
  simp [packet, both, forall_and]

theorem distribute (s : Term r α) (p : Program r α) (x : Input r α) :
    eval (p.map (both s)) x = (hit s x && eval p x) := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp [step, together, ih, Bool.and_xor_distrib_left]

theorem product (p q : Program r α) (x : Input r α) :
    eval (combine p q) x = (eval p x && eval q x) := by
  induction p with
  | nil => simp [combine]
  | cons t ts ih =>
    simp [combine, step, sequential, distribute, Bool.and_xor_distrib_right] at ih ⊢
    exact ih

theorem size (p q : Program r α) : (combine p q).length = p.length*q.length := by
  induction p with
  | nil => simp [combine]
  | cons t ts ih =>
    simp [combine, Nat.add_comm] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul]

theorem adapt (f : Fin r → β → α) (p : Program r α) (y : Input r β) :
    wire (pull f p) y = wire p (fun i => f i (y i)) := by
  rw [wire, pull, List.map_map]
  rfl

theorem cost (f : Fin r → β → α) (p : Program r α) (y : Input r β) :
    busy (pull f p) y = busy p (fun i => f i (y i)) := by
  rw [busy, busy, adapt]
  simp [pull]

theorem tally (s : Term r α) (p : Program r α) (x : Input r α) :
    count (wire (s::p) x) = (hit s x).toNat + count (wire p x) := by
  simp only [hit, count, wire, List.map_cons, List.countP_cons]
  cases all (packet s x) <;> simp [Nat.add_comm]

theorem block (s : Term r α) (p : Program r α) (x : Input r α) :
    count (wire (p.map (both s)) x) = (hit s x).toNat * count (wire p x) := by
  induction p with
  | nil => simp [count, wire]
  | cons t ts ih =>
    rw [List.map_cons, tally, ih, together, tally, Nat.mul_add]
    cases hit s x <;> cases hit t x <;> simp

theorem countProduct (p q : Program r α) (x : Input r α) :
    count (wire (combine p q) x) = count (wire p x) * count (wire q x) := by
  have append (p q : Program r α) : count (wire (p ++ q) x) =
      count (wire p x) + count (wire q x) := by simp [count, wire]
  induction p with
  | nil => simp [count, wire, combine]
  | cons t ts ih =>
    rw [show combine (t :: ts) q = q.map (both t) ++ combine ts q from rfl, append, block,
      ih, tally, Nat.add_mul]

def Fits (p : Program r α) := 0 < p.length ∧ p.length ≤ 65535

theorem addFits (p q : Program r α) (a : Fits p) (b : Fits q) :
    Fits (p ++ q) ↔ p.length + q.length ≤ 65535 := by
  unfold Fits at *
  rw [List.length_append]
  omega

theorem productFits (p q : Program r α) (a : Fits p) (b : Fits q) :
    Fits (combine p q) ↔ p.length * q.length ≤ 65535 := by
  rw [Fits, size]
  exact and_iff_right (Nat.mul_pos a.1 b.1)

end Pinwheel.Collective.Interaction
