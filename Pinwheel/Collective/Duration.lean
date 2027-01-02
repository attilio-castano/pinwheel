import Pinwheel.Collective.Compatibility

/-! The BUSY duration is an integer sum. Each extra clock is
the product of one bit from every participant. The same program
can therefore count a set intersection of arbitrary arity. -/
namespace Pinwheel.Collective.Duration

open Blackboard

abbrev Word (k : Nat) := Fin k → Bool
abbrev Rows (r k : Nat) := Input r (Word k)
abbrev Column (r : Nat) := Fin r → Bool

variable {r k d w : Nat}

def column (x : Rows r k) (j : Fin k) : Column r := fun i => x i j

def all (c : Column r) := decide (∀ i, c i)

def columns (x : Rows r k) := List.ofFn (column x)

def count (cs : List (Column r)) := cs.countP all
def duration (cs : List (Column r)) := 5*cs.length + count cs

def Disjoint (x : Rows r k) := ∀ j, ∃ i, x i j = false

/-- Exactly one party omits each element. -/
def unique (xs : Fin k → Fin r) : Rows r k := fun i j => i != xs j

def boot := 1+3*245
def close (k : Nat) := 338+6*k
def chunks (k : Nat) := (k+63)/64
def release (k : Nat) := max (245+248*chunks k) (close k)
def cold (k : Nat) := boot+release k+245

theorem empty (x : Rows r k) : count (columns x) = 0 ↔ Disjoint x := by
  simp [count, List.countP_eq_zero, columns, all, column, Disjoint]

theorem step (c : Column r) (cs : List (Column r)) :
    duration (c::cs) = 5+(all c).toNat+duration cs := by
  simp [duration, count, List.countP_cons, Bool.toNat]
  cases all c <;> simp only [Bool.false_eq_true, if_true, if_false, cond_false, cond_true] <;> omega

theorem deadline (x : Rows r k) : 337 + duration (columns x) < close k := by
  have lim : count (columns x) ≤ (columns x).length := List.countP_le_length
  have len : (columns x).length = k := List.length_ofFn
  unfold close duration
  omega

theorem accepted (xs : Fin k → Fin r) : Disjoint (unique xs) := by
  exact fun j => ⟨xs j, by simp [unique]⟩

theorem identify (xs ys : Fin k → Fin r)
    (mix : ∀ i, Disjoint (replace (unique xs) (unique ys) i)) : xs = ys := by
  funext j
  obtain ⟨i, miss⟩ := mix (xs j) j
  simp [replace] at miss
  split at miss <;> simp [unique] at miss <;> grind

theorem lower {u : Plan (r+1) (Word k)} (two : 1 ≤ r) (some : 0 < k)
    (ok : u.Correct Disjoint) (room : Plan.fits w u d) : (r+1)^k < (w+1)^d := by
  have no : ¬Disjoint (r := r+1) (k := k) (fun _ _ => true) := by
    intro yes
    obtain ⟨_, bad⟩ := yes ⟨0, some⟩
    contradiction
  refine Plan.strict (fun i => unique (Compatibility.digits r k i)) (fun _ => accepted _)
    ?_ no (by omega) ok room
  exact fun _ _ h _ => Compatibility.digits_injective r k (identify _ _ h)

theorem serial {u : Plan 128 (Word k)} (some : 0 < k)
    (ok : u.Correct Disjoint) (room : Plan.fits 1 u d) : 7*k+1 ≤ d := by
  have limit := lower (r := 127) (u := u) (by decide) some ok room
  change (2^7)^k < 2^d at limit
  rw [← Nat.pow_mul] at limit
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp limit

theorem faster {u : Plan 128 (Word k)} (wide : 1319 ≤ k)
    (ok : u.Correct Disjoint) (room : Plan.fits 1 u d) : cold k < d := by
  have := serial (by omega) ok room
  unfold cold boot release chunks close
  omega

theorem census : cold 2048 = 13607 ∧ 128*cold 2048 = 1741696 ∧
    7*2048+1 = 14337 ∧ 337+5*2048+731 = 11308 := by
  decide +kernel

/-- `pad` is the low duration minus one. The first eligible raw
sample is that many clocks after reservation. -/
def wait (pad : Nat) (c : Column r) :=
  if all c then pad+2 else max 1 pad

def clocks (pad : Nat) (cs : List (Column r)) :=
  (4+max 1 pad)*cs.length + (pad+2-max 1 pad)*count cs

theorem shortest (cs : List (Column r)) : clocks 0 cs = duration cs := by
  simp [clocks, duration]

theorem split (pad : Nat) (c : Column r) (cs : List (Column r)) :
    clocks pad (c::cs) = wait pad c + 4 + clocks pad cs := by
  simp only [clocks, List.length_cons, count, List.countP_cons, wait]
  cases all c <;> simp [Nat.mul_succ] <;> omega

end Pinwheel.Collective.Duration
