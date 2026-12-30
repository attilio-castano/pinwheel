import Pinwheel.Collective.Rates

/-! A checked potential on unordered panels. Rather than assume exact
reachability of the proposed graph, check each successor that still
separates the inputs. Extra vertices cannot invalidate the bound. -/
namespace Pinwheel.Collective.Feedback.Rate

open Index

/-- Each packed row holds k state indices, a five-bit height and
two nine-bit successor indices. The checker validates membership
under both symbols whenever the states stay distinct. -/
structure Atlas where
  k : Nat
  n : Nat
  bits : Nat

namespace Atlas
variable (a : Atlas)

def cell (i : Nat) := a.bits >>> ((6*a.k+23)*i)
def row (i : Nat) : Panel :=
  (List.range a.k).map fun j => (a.cell i >>> (6*j)) % 64
def rank (i : Nat) := (a.cell i >>> (6*a.k)) % 32
def target (i : Nat) (b : Bool) :=
  (a.cell i >>> (6*a.k+5+9*b.toNat)) % 512

def edge (i : Nat) (b : Bool) :=
  let images := action [b] (a.row i)
  let j := a.target i b
  if images.Nodup then
    decide (j < a.n) && images.isPerm (a.row j) &&
    decide (large.excess (a.row i) [b] + a.rank i ≤ (a.rank j : Int))
  else true

def Verified := ∀ i : Fin a.n, ∀ b : Bool, a.edge i.val b = true

variable {a} {xs ys : Panel} {w : Word} {i : Nat}

theorem step (ok : a.Verified) (lt : i < a.n) (b : Bool)
    (live : (action [b] (a.row i)).Nodup) :
    ∃ j, j < a.n ∧ (action [b] (a.row i)).Perm (a.row j) ∧
      large.excess (a.row i) [b] + a.rank i ≤ (a.rank j : Int) := by
  have edgeOK := ok ⟨i,lt⟩ b
  simp only [edge, if_pos live, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at edgeOK
  exact ⟨a.target i b, edgeOK.1.1, edgeOK.1.2, edgeOK.2⟩

theorem path (ok : a.Verified) (lt : i < a.n)
    (live : (action w (a.row i)).Nodup) :
    ∃ j, j < a.n ∧ (action w (a.row i)).Perm (a.row j) ∧
      large.excess (a.row i) w + a.rank i ≤ (a.rank j : Int) := by
  induction w generalizing i
  · refine ⟨i, lt, ?_, ?_⟩
    · simp [action, show arrive [] = id from rfl]
    simp [Face.excess, total, Weight.bill, List.map_const']
  rename_i b w ih
  rw [show b::w = [b]++w from rfl] at live ⊢
  obtain ⟨j, bound, perm, debit⟩ := step ok lt b (survive live)
  have carry := perm.map (arrive w)
  rw [action_append] at live ⊢
  obtain ⟨k, hk, endAt, fee⟩ := ih bound (carry.nodup live)
  refine ⟨k, hk, carry.trans endAt, ?_⟩
  rw [append, changed perm]
  omega

theorem leakage (ok : a.Verified) (lt : i < a.n)
    (live : (action w (a.row i)).Nodup) :
    large.excess (a.row i) w < 32 := by
  obtain ⟨j, _, _, cost⟩ := path ok lt live
  have endBound : a.rank j < 32 := Nat.mod_lt _ (by decide)
  omega

theorem repeat_cycle (cycle : (action w xs).Perm xs) (n : Nat) :
    ∃ v, (action v xs).Perm xs ∧ large.excess xs v = (n : Int)*large.excess xs w := by
  induction n
  · refine ⟨[], ?_, ?_⟩
    · simp [action, show arrive [] = id from rfl]
    simp [Face.excess, total, Weight.bill, List.map_const']
  rename_i n ih
  obtain ⟨v, same, cost⟩ := ih
  refine ⟨w++v, ?_, ?_⟩
  · rw [action_append]
    exact (cycle.map (arrive v)).trans same
  rw [append, changed cycle, cost, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

theorem cycle (ok : a.Verified) (lt : i < a.n) (mem : xs.Perm (a.row i))
    (live : xs.Nodup) (looped : (action w xs).Perm xs) :
    w.length * xs.length + 11 * total true xs w ≤ 8 * total false xs w := by
  obtain ⟨v, perm, cost⟩ := repeat_cycle looped 32
  have sep : (action v (a.row i)).Nodup := (mem.map (arrive v)).nodup (perm.symm.nodup live)
  have cap := leakage ok lt sep
  rw [← changed mem, cost] at cap
  simp only [Face.excess, large] at cap
  omega

end Atlas

def four (i : Digit) := (List.range 5).eraseIdx i.val

def wide := List.range 5

/-- This search can be replaced by any producer of the verified rows.
First enumerate possible panels. Then relax the height constraints
until stable. A bogus result simply fails the separate kernel check. -/
def synthesize (initial : Array Panel) : Atlas := Id.run do
  let k := initial[0]!.length
  let mut rows := initial
  let mut ids : Std.HashMap Panel Nat := {}
  for i in [:rows.size] do
    ids := ids.insert rows[i]! i
  let mut edges : Array (Nat × Nat × Int) := #[]
  let mut codes : Array Nat := #[]
  for i in [0:512] do
    if i ≥ rows.size then break
    let xs := rows[i]!
    let mut code := xs.foldr (fun x z => x + 64*z) 0
    for b in [false, true] do
      let next := (action [b] xs).mergeSort
      if next.Nodup then
        unless ids.contains next do
          ids := ids.insert next rows.size
          rows := rows.push next
        let j := ids.getD next 0
        code := code + (j <<< (6*k+5+9*b.toNat))
        edges := edges.push (i,j,large.excess xs [b])
    codes := codes.push code
  let mut costs : Array Nat := Array.replicate rows.size 0
  for _ in [:rows.size] do
    let mut changed := false
    for (i,j,d) in edges do
      let raised := (d + costs[i]!).toNat
      if costs[j]! < raised then
        costs := costs.set! j raised
        changed := true
    unless changed do break
  let mut bits : Nat := 0
  for i in [:codes.size] do
    let z := codes[i]! + (costs[i]! <<< (6*k))
    bits := bits + (z <<< ((6*k+23)*i))
  return ⟨k, rows.size, bits⟩

def fourStarts := ((List.finRange 5).map four).toArray

end Pinwheel.Collective.Feedback.Rate
