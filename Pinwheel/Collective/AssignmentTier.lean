import Pinwheel.Collective.AssignmentSelection

/-! An ordinal label occupies the position of its leading one. A missing unit has level d+1. -/
namespace Pinwheel.Collective.Assignment

variable {xs ys us vs zs : List Nat} {x y a b d k n j m : Nat}

def tier : Nat → Nat → Nat
  | 0,_ => 1
  | d+1,x => if 2^d ≤ x then 1 else tier d x + 1

def level : List Bool → Nat
  | [] => 1
  | b::bs => if b then 1 else level bs + 1

def pool (d k : Nat) (zs : List Nat) :=
  zs.map (tier d) ++ List.replicate k (d+1)

def supplyList (d k : Nat) (zs : List Nat) := (pool d k zs).take k

variable {bs : List Bool}

theorem range : 1 ≤ tier d x ∧ tier d x ≤ d+1 := by
  induction d
  · simp [tier]
  rename_i d ih
  rw [tier]
  split <;> omega

theorem zero : tier d 0 = d+1 := by
  induction d
  · rfl
  rename_i d ih
  rw [tier,if_neg (Nat.not_le.mpr (Nat.pow_pos (by decide))),ih]

theorem priority (le : x ≤ y) : tier d y ≤ tier d x := by
  induction d
  · exact Nat.le_refl _
  rename_i d ih
  rw [tier,tier]
  split <;> split <;> omega

theorem leading : level bs = tier bs.length (Radix.value bs) := by
  induction bs
  · rfl
  rename_i b bs ih
  have h := Radix.fits bs
  cases b <;> simp [Radix.value,level,tier,ih,Nat.not_le.mpr h]

theorem allZero (h : x < 2^d) : tier d x = d+1 ↔ x = 0 := by
  induction d
  · simpa [tier] using h
  rename_i d ih
  rw [tier]
  split
  · have p : 0 < 2^d := Nat.pow_pos (by decide)
    omega
  · rw [Nat.succ.injEq,ih (by omega)]

theorem available : (supplyList d k zs).length = k := by
  rw [supplyList,List.length_take,pool,List.length_append,List.length_replicate]
  omega

theorem supplyStep : supplyList d (k+1) (x::zs) = tier d x :: supplyList d k zs := by
  simp only [supplyList,pool,List.map_cons,List.cons_append,List.take_succ_cons,
    List.take_append,List.take_replicate]
  rw [Nat.min_eq_left (show k-(zs.map (tier d)).length ≤ k+1 by omega),
    Nat.min_eq_left (show k-(zs.map (tier d)).length ≤ k by omega)]

theorem supplyEmpty : supplyList d k [] = List.replicate k (d+1) := by
  simp [supplyList,pool]

theorem bounds : ∀ x ∈ pool d k zs, x ≤ d+1 := by
  intro x z
  rcases List.mem_append.mp z with a|a
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp a
    exact range.2
  · rw [(List.mem_replicate.mp a).2]
    exact Nat.le_refl _

theorem sortedPool (h : zs.Pairwise (· > ·)) : Ordered (pool d k zs) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr (h.imp (fun a => priority (Nat.le_of_lt a))),?_,?_⟩
  · simp
  · intro x p y q
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp p
    rw [(List.mem_replicate.mp q).2]
    exact range.2

end Pinwheel.Collective.Assignment
