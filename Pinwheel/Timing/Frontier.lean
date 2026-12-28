import Pinwheel.Timing.Propagation

/-! A pruned alternative to one traversal per launch. Early arrivals use
their time as the score. Late arrivals use the negative of their time.
Common-clock correction adds a nonnegative launch-specific penalty in
either ordering. Keep a candidate if that penalty might make it win.

The proof checks every propagation step, independently of how the short
lists were built. It assumes the clock correction for this capture lies
in the given interval for each launch. -/
namespace Pinwheel.Timing.Frontier

open Pinwheel.Timing.Propagation

structure Label where
  start : Nat
  cost : Int
  deriving Repr, BEq

abbrev Labels := Array (List Label)

def row (t : Labels) (v : Nat) : List Label := t[v]?.getD []

def Label.value (x : Label) (penalty : Nat → Int) : Int := x.cost + penalty x.start

def Label.shift (x : Label) (weight : Int) : Label := ⟨x.start, x.cost + weight⟩

def Label.beats (x y : Label) (radius : Nat → Int) : Bool :=
  decide (x.start = y.start ∧ x.cost ≤ y.cost) || decide (x.cost + radius x.start ≤ y.cost)

def wins (pool : List Label) (radius : Nat → Int) (y : Label) : Bool :=
  pool.any fun x => x.beats y radius

theorem wins_bound {pool : List Label} {radius : Nat → Int} {y : Label}
    (ok : wins pool radius y = true) (p : Nat → Int) (bounds : ∀ v, 0 ≤ p v ∧ p v ≤ radius v) :
    ∃ x ∈ pool, x.value p ≤ y.value p := by
  obtain ⟨x, mem, fits⟩ := List.any_eq_true.mp ok
  refine ⟨x, mem, ?_⟩
  simp only [Label.beats, Bool.or_eq_true, decide_eq_true_eq, Label.value] at fits ⊢
  exact fits.elim
    (fun h => Int.add_le_add h.2 (Int.le_of_eq (congrArg p h.1)))
    (fun h => Int.le_trans (Int.add_le_add (Int.le_refl _) (bounds x.start).2)
      (Int.le_trans h (Int.le_add_of_nonneg_right (bounds y.start).1)))

def signed (late : Bool) (t : Int) : Int := if late then -t else t

def weight (late : Bool) (a : Arc) : Int := if late then -a.delay.hi else a.delay.lo

theorem weight_le (late : Bool) {a : Arc} {d : Int} (hd : a.delay.has d) :
    weight late a ≤ signed late d := by
  exact match late with
  | false => hd.1
  | true => Int.neg_le_neg hd.2

theorem signed_add (late : Bool) (t d : Int) :
    signed late (t + d) = signed late t + signed late d := by
  exact match late with
  | false => rfl
  | true => Int.neg_add

/-- Every path starts with one virtual launch edge. The start tag is
the first physical vertex and stays fixed through all subsequent arcs. -/
inductive Walk (edges : List Arc) : Nat → Nat → Int → Prop where
  | start {a d} (mem : a ∈ edges) (root : a.src = 0)
      (valid : a.delay.has d) : Walk edges a.dst a.dst d
  | step {a start t d} (mem : a ∈ edges) (internal : a.src ≠ 0)
      (prior : Walk edges start a.src t) (valid : a.delay.has d) :
      Walk edges start a.dst (t + d)

def checkArc (late : Bool) (radius : Nat → Int) (t : Labels) (a : Arc) : Bool :=
  let dest := row t a.dst
  let dt := weight late a
  if a.src = 0 then wins dest radius ⟨a.dst, dt⟩
  else (row t a.src).all fun x => wins dest radius (x.shift dt)

def check (late : Bool) (radius : Nat → Int) (t : Labels) (edges : List Arc) : Bool :=
  edges.all (checkArc late radius t)

/-- A single certificate covers every capture and every admissible
correction function. No discarded path can make the minimum worse. -/
theorem sound {late : Bool} {radius : Nat → Int} {t : Labels} {edges : List Arc}
    (ok : check late radius t edges = true) (p : Nat → Int)
    (bounds : ∀ v, 0 ≤ p v ∧ p v ≤ radius v)
    {s v : Nat} {arrival : Int} (path : Walk edges s v arrival) :
    ∃ x ∈ row t v, x.value p ≤ signed late arrival + p s := by
  induction path
  case start a d mem root valid =>
    have checked := List.all_eq_true.mp ok a mem
    simp only [checkArc, root, if_true] at checked
    obtain ⟨x, loc, win⟩ := wins_bound checked p bounds
    exact ⟨x, loc, Int.le_trans win (Int.add_le_add (weight_le late valid) (Int.le_refl _))⟩
  case step a start priorTime d mem internal _ valid ih =>
    have checked := List.all_eq_true.mp ok a mem
    simp only [checkArc, if_neg internal] at checked
    obtain ⟨y, src, bound⟩ := ih
    obtain ⟨x, dst, win⟩ := wins_bound (List.all_eq_true.mp checked y src) p bounds
    refine ⟨x, dst, Int.le_trans win ?_⟩
    have next := Int.add_le_add bound (weight_le late valid)
    simpa only [Label.value, Label.shift, signed_add, Int.add_assoc, Int.add_comm, Int.add_left_comm] using next

/-- A bounded score cuts off the list. Below the cutoff keep the smallest
cost for each distinct launch. This generator is separate from the check. -/
def compress (radius : Nat → Int) : List Label → List Label
  | [] => []
  | [x] => [x]
  | x :: xs => Id.run do
    let upper (l : Label) := l.cost + radius l.start
    let best := xs.foldl (fun a b => if upper a ≤ upper b then a else b) x
    let cutoff := upper best
    let mut keep : Std.HashMap Nat Int := {}
    for z in x :: xs do
      if z.start != best.start && z.cost < cutoff then
        keep := keep.insert z.start (min z.cost (keep.getD z.start z.cost))
    let mut answer := [best]
    for (start, cost) in keep do
      answer := ⟨start, cost⟩ :: answer
    return answer

/-- Generate in increasing vertex order. Reject results that fail to
cover a single original edge, including edges out of the virtual root. -/
def solve (late : Bool) (radius : Nat → Int) (n : Nat) (edges : List Arc) : Option Labels := Id.run do
  let mut fanin : Array (List Arc) := Array.replicate n []
  for a in edges do
    if a.src ≥ a.dst || a.dst ≥ n then return none
    fanin := fanin.modify a.dst (a :: ·)
  let mut table : Labels := Array.emptyWithCapacity n
  for incoming in fanin do
    let mut candidates := []
    for a in incoming do
      let dt := weight late a
      if a.src == 0 then
        candidates := ⟨a.dst, dt⟩ :: candidates
      else
        for x in row table a.src do
          candidates := x.shift dt :: candidates
    table := table.push (compress radius candidates)
  if check late radius table edges then return some table
  return none

end Pinwheel.Timing.Frontier
