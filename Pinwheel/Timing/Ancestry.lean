import Pinwheel.Timing.Clock

/-! Clock trees numbered in topological order. The root is 0. On valid
indices the parent is read directly. Missing or invalid entries have a
total, strictly descending fallback. The physical reader rejects them. -/

namespace Pinwheel.Timing.Ancestry

def parent (tree : Array Nat) (v : Nat) : Nat :=
  min (tree[v]?.getD 0) (v - 1)

inductive Ancestor (tree : Array Nat) (u : Nat) : Nat → Prop where
  | self : Ancestor tree u u
  | up {v} (h : Ancestor tree u (parent tree v)) : Ancestor tree u v

variable {tree : Array Nat} {a b u : Nat}

theorem parent_lt (tree : Array Nat) {v : Nat} (positive : 0 < v) : parent tree v < v := by
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt positive (by decide))


theorem Ancestor.le (h : Ancestor tree u a) : u ≤ a := by
  induction h
  case self => exact Nat.le_refl _
  case up ih => exact Nat.le_trans ih (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _))

theorem Ancestor.descend (h : Ancestor tree u a) (lt : u < a) :
    Ancestor tree u (parent tree a) := by
  cases h
  case self => exact (Nat.lt_irrefl _ lt).elim
  case up h => exact h

def climb (tree : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    if x < y then climb tree n x (parent tree y)
    else if y < x then climb tree n (parent tree x) y
    else x

def common (tree : Array Nat) (x y : Nat) : Nat := climb tree (x + y + 1) x y

structure Deepest (tree : Array Nat) (x y z : Nat) : Prop where
  first : Ancestor tree z x
  second : Ancestor tree z y
  deepest : ∀ p, Ancestor tree p x → Ancestor tree p y → Ancestor tree p z

private theorem climb_correct {n : Nat} (enough : a + b < n) :
    Deepest tree a b (climb tree n a b) := by
  induction n generalizing a b
  case zero => omega
  rename_i n ih
  rw [climb]
  split
  case isTrue lt =>
    have step := parent_lt tree (Nat.zero_lt_of_lt lt)
    have h := ih (a := a) (b := parent tree b) (by omega)
    exact ⟨h.first, .up h.second, fun p ha hb =>
      h.deepest p ha (hb.descend (Nat.lt_of_le_of_lt ha.le lt))⟩
  split
  case isTrue lt =>
    have h := ih (a := parent tree a) (b := b)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (parent_lt tree (Nat.zero_lt_of_lt lt)) b)
        (Nat.le_of_lt_succ enough))
    exact ⟨.up h.first, h.second, fun p ha hb =>
      h.deepest p (ha.descend (Nat.lt_of_le_of_lt hb.le lt)) hb⟩
  have eq : b = a := by omega
  exact ⟨.self, eq.symm ▸ Ancestor.self, fun _ h _ => h⟩

theorem common_correct (tree : Array Nat) (a b : Nat) :
    Deepest tree a b (common tree a b) :=
  climb_correct (Nat.lt_succ_self _)

/-- The one edge check on each clock node bounds *every* correction,
including discarded launches which the fast replay never evaluates. -/
theorem Ancestor.width_le (width : Nat → Int)
    (step : ∀ v, width (parent tree v) ≤ width v) (h : Ancestor tree u a) :
    width u ≤ width a := by
  induction h
  case self => exact Int.le_refl _
  case up ih => exact Int.le_trans ih (step _)

def width (widths : Array Int) (v : Nat) : Int := widths[v]?.getD 0

def valid (tree : Array Nat) (widths : Array Int) : Bool :=
  decide (tree.size = widths.size ∧ width widths 0 = 0) &&
    (List.range widths.size).all fun v =>
      decide (0 ≤ width widths v ∧ width widths (parent tree v) ≤ width widths v)

private theorem local_bound {w : Array Int} (ok : valid tree w = true) (v : Nat) :
    0 ≤ width w v ∧ width w (parent tree v) ≤ width w v := by
  obtain ⟨header, rows⟩ := Bool.and_eq_true_iff.mp ok
  by_cases inside : v < w.size
  · exact of_decide_eq_true (List.all_eq_true.mp rows v (List.mem_range.mpr inside))
  obtain ⟨size, root⟩ := of_decide_eq_true header
  have p : parent tree v = 0 := by simp [parent, Array.getElem?_eq_none (show tree.size ≤ v by omega)]
  rw [p, root]
  simp [width, Array.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem bounds {w : Array Int} (ok : valid tree w = true) (x y : Nat) :
    0 ≤ width w (common tree x y) ∧ width w (common tree x y) ≤ width w x :=
  ⟨(local_bound ok _).1,
    (common_correct tree x y).first.width_le _ (fun v => (local_bound ok v).2)⟩

end Pinwheel.Timing.Ancestry
