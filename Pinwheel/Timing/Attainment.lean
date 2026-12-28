import Pinwheel.Timing.Frontier
import Pinwheel.Timing.Ancestry

/-! The coverage check in Frontier permits conservative overestimates of
the worst delay. Also check a local predecessor for every retained score.
A failure then has a witness in the supplied interval graph. This does
not establish functional sensitization or simultaneous silicon delays. -/

namespace Pinwheel.Timing.Attainment

open Pinwheel.Timing.Propagation Pinwheel.Timing.Frontier

abbrev Index := Array (List Arc)

def add (t : Index) (a : Arc) : Index := t.modify a.dst (a :: ·)

def incoming (t : Index) (v : Nat) := t[v]?.getD []

def index (n : Nat) (edges : List Arc) : Index := edges.foldl add (Array.replicate n [])

private theorem member {t : Index} {a b : Arc} {v : Nat}
    (h : a ∈ incoming (add t b) v) : a = b ∨ a ∈ incoming t v := by
  simp only [incoming, add, Array.getElem?_modify] at *
  cases eq : t[v]? <;> split at h <;> simp_all

private theorem fold_member {t : Index} {a : Arc} {edges : List Arc} {v : Nat}
    (mem : a ∈ incoming (edges.foldl add t) v) : a ∈ edges ∨ a ∈ incoming t v := by
  induction edges generalizing t
  case nil => exact .inr mem
  case cons b bs ih =>
    exact (ih (t := add t b) mem).elim (fun h => .inl (List.mem_cons_of_mem _ h))
      (fun h => (member h).imp_left (fun he => List.mem_cons.mpr (.inl he)))

theorem index_member {a : Arc} {n v : Nat} {edges : List Arc}
    (h : a ∈ incoming (index n edges) v) : a ∈ edges := by
  refine (fold_member h).resolve_right ?_
  simp only [incoming, Array.getElem?_replicate]
  split <;> simp

/-- A retained score is justified by a single incoming edge. Include
the topological order in the check so a cycle cannot justify itself. -/
def derives (late : Bool) (t : Labels) (v : Nat) (x : Label) (a : Arc) : Bool :=
  decide (a.src < v ∧ a.dst = v ∧ a.delay.lo ≤ a.delay.hi) &&
    if a.src = 0 then decide (x.start = v ∧ x.cost = weight late a)
    else (row t a.src).any fun y =>
      decide (x.start = y.start ∧ x.cost = y.cost + weight late a)

def check (late : Bool) (t : Labels) (edges : List Arc) : Bool :=
  let byDst := index t.size edges
  (List.range t.size).all fun v =>
    (row t v).all fun x => (incoming byDst v).any (derives late t v x)

private theorem in_bounds {t : Labels} {v : Nat} {x : Label} (mem : x ∈ row t v) :
    v < t.size := by
  refine Classical.byContradiction fun h => ?_
  simp [row, Array.getElem?_eq_none (Nat.le_of_not_gt h)] at mem

private theorem edge_time {a : Arc} (late : Bool) (ok : a.delay.lo ≤ a.delay.hi) :
    ∃ d, a.delay.has d ∧ signed late d = weight late a := by
  cases late
  case false => exact ⟨_, ⟨Int.le_refl _, ok⟩, rfl⟩
  case true => exact ⟨_, ⟨ok, Int.le_refl _⟩, rfl⟩

theorem witness {late : Bool} {t : Labels} {edges : List Arc}
    (ok : check late t edges = true) {v : Nat} {x : Label} (mem : x ∈ row t v) :
    ∃ arrival, Walk edges x.start v arrival ∧ signed late arrival = x.cost := by
  induction v using Nat.strongRecOn generalizing x
  rename_i v ih
  have hv := List.all_eq_true.mp ok v (List.mem_range.mpr (in_bounds mem))
  obtain ⟨a, ha, step⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv x mem)
  simp only [derives, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨lt, rfl, valid⟩, next⟩ := step
  obtain ⟨d, hd, eq⟩ := edge_time late valid
  split at next
  case isTrue root =>
    exact ⟨d, (of_decide_eq_true next).1.symm ▸ Walk.start (index_member ha) root hd,
      eq.trans (of_decide_eq_true next).2.symm⟩
  rename_i internal
  obtain ⟨y, hy, back⟩ := List.any_eq_true.mp next
  obtain ⟨prior, path, cost⟩ := ih a.src lt hy
  refine ⟨prior + d, (of_decide_eq_true back).1.symm ▸ Walk.step (index_member ha) internal path hd, ?_⟩
  rw [signed_add, cost, eq, (of_decide_eq_true back).2]

def offset (late : Bool) (c : Clock.Constraints) (capture : Span) : Int :=
  if late then c.period + capture.lo - c.uncertainty - c.setup
  else -capture.hi - c.uncertainty - c.hold

theorem score_eq (late : Bool) (c : Clock.Constraints) (capture shared : Span) (arrival : Int) :
    let m := Clock.margin c ⟨arrival, arrival⟩ capture shared
    signed late arrival + (shared.hi - shared.lo) + offset late c capture =
      if late then m.setup else m.hold := by
  cases late <;> simp only [signed, offset, Clock.margin, Bool.false_eq_true, if_false, if_true]
  all_goals omega

def minimum (pool : List Label) (p : Nat → Int) (k : Int) (launch : Nat) (slack : Int) : Bool :=
  (pool.any fun x => decide (x.start = launch ∧ x.value p + k = slack)) &&
  pool.all fun x => decide (slack ≤ x.value p + k)

/-- Exact signed slack, including a path from the reported launch.
Use the setup or hold offset above. The graph, interval endpoints and
bounded common-clock correction remain explicit inputs. -/
theorem exact_minimum {late : Bool} {radius p : Nat → Int} {t : Labels}
    {edges : List Arc} {launch v : Nat} {k slack : Int}
    (covers : Frontier.check late radius t edges = true)
    (realized : check late t edges = true)
    (bounds : ∀ i, 0 ≤ p i ∧ p i ≤ radius i)
    (result : minimum (row t v) p k launch slack = true) :
    (∃ d, Walk edges launch v d ∧ signed late d + p launch + k = slack) ∧
    (∀ s d, Walk edges s v d → slack ≤ signed late d + p s + k) := by
  obtain ⟨first, least⟩ := Bool.and_eq_true_iff.mp result
  obtain ⟨x, mem, hit⟩ := List.any_eq_true.mp first
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true hit
  obtain ⟨t₀, path, eq⟩ := witness realized mem
  refine ⟨⟨t₀, path, congrArg (fun a => a + p x.start + k) eq⟩, fun s d walk => ?_⟩
  obtain ⟨y, hy, le⟩ := Frontier.sound covers p bounds walk
  exact Int.le_trans (of_decide_eq_true (List.all_eq_true.mp least y hy))
    (Int.add_le_add le (Int.le_refl k))

/-- Recover one realizing path for a retained score, in time order. The
predecessor must exactly justify the signed time and launch. -/
def path? (late : Bool) (t : Labels) (byDst : Index) (v : Nat) (target : Label) :
    Option (List Arc) := Id.run do
  let mut i := v
  let mut x := target
  let mut path := []
  for _ in [0:v] do
    let some a := (incoming byDst i).find? (derives late t i x) | return none
    path := a :: path
    if a.src == 0 then return some path
    let some y := (row t a.src).find? fun y =>
      y.start == x.start && x.cost == y.cost + weight late a | return none
    i := a.src
    x := y
  return none

def credit (tree : Array Nat) (widths : Array Int) (leaf : Nat → Nat) (capture s : Nat) : Int :=
  Ancestry.width widths (Ancestry.common tree (leaf s) capture)

/-- An exact decision for a fixed graph, corner, capture transition and
check type. The two extrema can have different witnesses. This includes
clock correction for *all* launch vertices by the ancestry theorem. -/
theorem closes_iff {tree : Array Nat} {w : Array Int} {leaf : Nat → Nat}
    {late : Bool} {t : Labels} {edges : List Arc} {launch v capture : Nat}
    {c : Clock.Constraints} {clk : Span} {slack : Int}
    (clock : Ancestry.valid tree w = true)
    (covers : Frontier.check late (fun i => Ancestry.width w (leaf i)) t edges = true)
    (realized : check late t edges = true)
    (result : minimum (row t v) (credit tree w leaf capture) (offset late c clk) launch slack = true)
    (guard : Int) :
    guard ≤ slack ↔ ∀ s d, Walk edges s v d →
      guard ≤ signed late d + credit tree w leaf capture s + offset late c clk := by
  obtain ⟨⟨d, path, hit⟩, safe⟩ := exact_minimum covers realized
    (fun i => Ancestry.bounds clock (leaf i) capture) result
  exact ⟨fun h s time walk => Int.le_trans h (safe s time walk),
    fun h => Int.le_trans (h launch d path) (Int.le_of_eq hit)⟩

end Pinwheel.Timing.Attainment
