import Std

/-! Serial addition in the time between successive guard tests.
This model consumes every raw sample from the start of the
first transmitter cell body. It does not reset at symbol boundaries.
The response trace leads the observed wire by five ticks. -/
namespace Pinwheel.Collective.Carry

abbrev Pair := Bool × Bool

def left : Bool → List Bool
  | false => [false, true, true, true, true, false, false]
  | true => [false, true, true, false, false, true, false]

def right : Bool → List Bool
  | false => left false
  | true => [false, false, false, true, true, true, false]

def frame (ab : Pair) : List Bool :=
  (List.zipWith (· && ·) (left ab.1) (right ab.2)).flatMap fun b => [b,b,b,b,true]

structure Trace where
  phase : Nat
  count : Nat
  response : List Bool

/-- Phase is the number of clocks until eligible, measured before
an edge. Accepting a high at s prevents a new hit before s+7.
Hence phases 6, 5 and 4 at t−5 correspond exactly to hits at
t−6, t−7 or t−8. These release the line for the sample at t. -/
def scan (q : Nat) : List Bool → Trace
  | [] => ⟨q, 0, []⟩
  | x :: xs =>
    let fire := q == 0 && x
    let r := scan (if fire then 6 else q-1) xs
    ⟨r.phase, fire.toNat + r.count, decide (4 ≤ q) :: r.response⟩

def number : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2*number bs

def read : Nat → List Bool → List Bool
  | 0, _ => []
  | n+1, z => z[22]?.getD false :: read n (z.drop 35)

def phase (c : Bool) : Nat := if c then 6 else 1

def Represents (q : Nat) (c : Bool) := q = phase c ∨ (q = 0 ∧ c = false)
deriving Decidable

theorem scan_append (xs ys : List Bool) (q : Nat) :
    scan q (xs ++ ys) =
    let x := scan q xs
    let y := scan x.phase ys
    ⟨y.phase, x.count + y.count, x.response ++ y.response⟩ := by
  induction xs generalizing q
  · simp [scan]
  · rename_i b xs ih
    simp only [List.cons_append, scan]
    rw [ih]
    simp [Nat.add_assoc]

def carry (ab : Pair) (c : Bool) : Bool := decide (2 ≤ ab.1.toNat + ab.2.toNat + c.toNat)

def Column (ab : Pair) (q : Nat) (c : Bool) : Prop :=
  let r := scan q (frame ab)
  r.response.length = 35 ∧ r.phase = phase (carry ab c) ∧ r.count = 4 ∧
  (r.response[22]?.getD false).toNat + 2*(carry ab c).toNat =
    ab.1.toNat + ab.2.toNat + c.toNat
deriving Decidable

theorem column (ab : Pair) (q : Nat) (c : Bool) (h : Represents q c) :
    Column ab q c := by
  obtain ⟨a,b⟩ := ab
  rcases h with rfl | ⟨rfl, rfl⟩
  · decide +revert +kernel
  · decide +revert +kernel

/-- Every input consumes four events. The two possible final phases
encode the high carry. The other bits are read at constant spacing,
independently of the operands or the times of individual events. -/
theorem addition (xs : List Pair) (q : Nat) (c : Bool) (h : Represents q c) :
    let r := scan q (xs.flatMap frame)
    r.count = 4*xs.length ∧ ∃ d : Bool, Represents r.phase d ∧
    number (read xs.length r.response) + 2^xs.length*d.toNat =
      number (xs.map Prod.fst) + number (xs.map Prod.snd) + c.toNat := by
  induction xs generalizing q c
  · refine ⟨rfl, c, h, ?_⟩
    simp [scan, read, number]
  · rename_i ab xs ih
    obtain ⟨len, state, count, sum⟩ := column ab q c h
    obtain ⟨tail, d, hd, eq⟩ := ih (scan q (frame ab)).phase (carry ab c) (.inl state)
    simp only [List.flatMap_cons, scan_append, List.length_cons, List.map_cons, read, number]
    rw [List.getElem?_append_left (by omega)]
    refine ⟨by omega, d, hd, ?_⟩
    rw [← len, List.drop_left, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

private theorem padding (xs : List Bool) : number (xs ++ [false]) = number xs := by
  induction xs <;> simp_all [number]

/-- A single extra all-zero column delivers the overflow on the
ordinary sum wire. No measurement of the final phase is required. -/
theorem full (xs : List Pair) :
    number (read (xs.length+1) (scan 0 ((xs ++ [(false,false)]).flatMap frame)).response) =
      number (xs.map Prod.fst) + number (xs.map Prod.snd) := by
  have start : Represents 0 false := .inr ⟨rfl, rfl⟩
  obtain ⟨_, c, hc, _⟩ := addition xs 0 false start
  obtain ⟨_, state, _, _⟩ := column (false,false) _ c hc
  obtain ⟨_, d, hd, eq⟩ := addition (xs ++ [(false,false)]) 0 false start
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, scan_append, state] at hd
  have : d = false := by cases c <;> cases d <;> simp [Represents, phase, carry] at hd ⊢
  simpa [this, padding] using eq

end Pinwheel.Collective.Carry
