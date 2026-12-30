import Pinwheel.Collective.Weight

/-! Linear bounds on the time-average charges of the feedback pair.
A panel is a list of possible starting states. A program that keeps
them distinguishable cannot merge any two at an intermediate slot. -/
namespace Pinwheel.Collective.Feedback.Rate

open Index Weight

abbrev Panel := List Nat
abbrev Word := List Bool

def total (side : Bool) (xs : Panel) (w : Word) :=
  (xs.map fun q => bill side q w).sum

structure Face where
  x : Int
  y : Int
  z : Int
  deriving Repr

/-- An upper bound of zero on the sum of xC+yE+z per path and slot. -/
def Face.excess (f : Face) (xs : Panel) (w : Word) : Int :=
  f.x * (total false xs w : Int) + f.y * (total true xs w : Int) +
  f.z * ((w.length * xs.length : Nat) : Int)

def ratio : Face := ⟨1, -2, 0⟩
def top : Face := ⟨0, 3, -1⟩
def small : Face := ⟨-6, 7, 1⟩
def large : Face := ⟨-8, 11, 1⟩

variable {xs ys : Panel} {w : Word} {f : Face}

theorem permute (g : Nat → Nat) (eq : xs.Perm ys) :
    (xs.map g).sum = (ys.map g).sum := by
  induction eq <;> simp_all <;> omega

theorem changed (eq : xs.Perm ys) (f : Face) (w : Word) :
    f.excess xs w = f.excess ys w := by
  unfold Face.excess total
  rw [permute _ eq, permute (fun q => bill true q w) eq, eq.length_eq]

theorem along (side : Bool) (xs : Panel) (v w : Word) :
    total side xs (v++w) = total side xs v + total side (action v xs) w := by
  induction xs
  · simp [total, action]
  rename_i q qs ih
  unfold total at ih ⊢
  simp only [action, List.map_cons, List.sum_cons, bill_append] at ih ⊢
  omega

theorem append (f : Face) (xs : Panel) (v w : Word) :
    f.excess xs (v++w) = f.excess xs v + f.excess (action v xs) w := by
  have size : (action v xs).length = xs.length := List.length_map _
  unfold Face.excess
  rw [along, along, List.length_append, size, Nat.add_mul]
  simp only [Int.natCast_add, Int.mul_add]
  omega

theorem split (f : Face) (q : Nat) (xs : Panel) (w : Word) :
    f.excess (q::xs) w = f.excess [q] w + f.excess xs w := by
  simp only [Face.excess, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons, List.length_nil, Nat.mul_succ, Nat.mul_zero, Nat.zero_add, Int.natCast_add, Int.mul_add]
  omega

theorem survive {v : Word} (full : (action (v++w) xs).Nodup) : (action v xs).Nodup := by
  rw [action_append] at full
  exact List.Pairwise.of_map (arrive w) (fun _ _ h e => h (congrArg _ e)) full

def height (p : List Nat) (q : Nat) := p[q]?.getD 0

def Charges (f : Face) (p : List Nat) := ∀ (i : Fin 36) (b : Bool),
  f.excess [i.val] [b] + height p i.val ≤ (height p (hop i.val b) : Int)

def price (p xs : List Nat) := (xs.map (height p)).sum

def Valid (xs : Panel) := ∀ q ∈ xs, q < 36

variable {p : List Nat}

theorem scalar (ok : Charges f p) (valid : Valid xs) (b : Bool) :
    f.excess xs [b] + price p xs ≤ (price p (action [b] xs) : Int) := by
  induction xs
  · simp [Face.excess, total, price, action]
  rename_i q xs ih
  have lim : f.excess [q] [b] + height p q ≤ (height p (hop q b) : Int) := ok ⟨_,valid q (.head _)⟩ b
  have rest := ih (fun i hi => valid i (.tail q hi))
  rw [split]
  simp only [price, action, List.map_cons, List.sum_cons, show arrive [b] = fun q => hop q b from rfl, Int.natCast_add] at rest ⊢
  omega

theorem scalar_word (ok : Charges f p) (valid : Valid xs) (w : Word) :
    f.excess xs w + price p xs ≤ (price p (action w xs) : Int) := by
  induction w generalizing xs
  · simp [Face.excess, total, action, show arrive [] = id from rfl, bill, List.map_const']
  rename_i b w ih
  have step := scalar ok valid b
  have tail : Valid (action [b] xs) := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (advance _ (valid _ hi)).1
  have more := ih tail
  rw [show b::w = [b] ++ w from rfl, append, action_append]
  omega

theorem scalar_cycle (ok : Charges f p) (valid : Valid xs)
    (cycle : (action w xs).Perm xs) : f.excess xs w ≤ 0 := by
  have lim := scalar_word ok valid w
  have eq : price p (action w xs) = price p xs := permute _ cycle
  omega

def ratioPrice := [0,1,1,1,2,1,0,2,2,1,1,1,1,1,1,0,2,1,2,2,1,2,0,0,2,2,1,1,1,1,1,2,2,2,0,0]
def topPrice := [2,1,0,0,0,1,2,0,0,1,2,2,0,1,1,2,0,0,0,0,1,0,2,2,0,0,2,2,1,1,1,0,0,0,2,2]
def smallPrice := [10,5,6,7,2,5,8,2,0,3,4,4,4,5,5,6,0,6,0,0,7,1,8,8,2,2,4,4,3,3,3,0,0,0,8,8]

theorem ratio_ok : Charges ratio ratioPrice := by
  unfold Charges
  decide +kernel

theorem top_ok : Charges top topPrice := by
  unfold Charges
  decide +kernel

theorem small_ok : Charges small smallPrice := by
  unfold Charges
  decide +kernel

theorem triangle (valid : Valid xs) (cycle : (action w xs).Perm xs) :
    total false xs w ≤ 2 * total true xs w ∧
    3 * total true xs w ≤ w.length * xs.length ∧
    w.length * xs.length + 7 * total true xs w ≤ 6 * total false xs w := by
  have a := scalar_cycle ratio_ok valid cycle
  have b := scalar_cycle top_ok valid cycle
  have c := scalar_cycle small_ok valid cycle
  simp only [Face.excess, ratio, top, small] at a b c
  omega

end Pinwheel.Collective.Feedback.Rate
