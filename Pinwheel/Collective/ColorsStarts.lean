import Pinwheel.Collective.ColorsRise
import Pinwheel.Collective.FiveMaximal

/-! Two cheap offers whose union is expensive must start their first
pass pairs at distinct positions within two places of each other. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
variable {p : Nat}

def delay : List Bool → Nat
  | false::v => delay v + 1
  | [] => 0
  | true::_ => 0

theorem silent (le : p ≤ delay u) : pulse u p = false := by
  induction u generalizing p
  · simp [delay] at le; rw [le,pulse]
  rename_i b u ih
  cases b
  · cases p
    · rfl
    rw [delay] at le
    exact (shiftOne _ _).trans (ih (by omega))
  rw [delay] at le
  rw [Nat.eq_zero_of_le_zero le,pulse]

theorem firstRise (yes : true ∈ u) : Rise u (delay u) := by
  refine ⟨silent (Nat.le_refl _),?_⟩
  induction u
  · contradiction
  rename_i b u ih
  cases b
  · rw [delay,shiftOne]
    exact ih (by simpa using yes)
  rfl

theorem unites (x y : SetOf n) : unite x y = unite y x := by
  funext i
  simp [unite,Bool.or_comm]

theorem invisible (no : true ∉ read w x) (y : SetOf n) :
    read w (unite x y) = read w y := by
  induction w
  · rfl
  rename_i g w ih
  change true ∉ g.val x :: read w x at no
  simp only [List.mem_cons,not_or] at no
  have off : g.val x = false := Bool.eq_false_iff.mpr (Ne.symm no.1)
  change g.val (unite x y) :: read w (unite x y) = g.val y :: read w y
  rw [g.property,off,Bool.false_or,ih no.2]

theorem visible (r : Short k (read w y)) (both : Rich k (read w (unite x y))) :
    true ∈ read w x := by
  apply Classical.byContradiction
  intro no
  rw [invisible no] at both
  have low := r.2
  rw [closeLaps] at low
  exact (Nat.ne_of_gt both.2.1) low

theorem soon (hk : 3 ≤ k) (l : Short k (read w x)) (r : Short k (read w y))
    (both : Rich k (read w (unite x y))) : delay (read w y) ≤ delay (read w x) + 2 := by
  apply Nat.le_of_not_lt
  intro late
  have rise := firstRise (visible r both)
  have a := (l.pair hk rise).2
  have b : pulse (read w y) (delay (read w x)+3) = false := silent (by omega)
  have c : pulse (read w y) (delay (read w x)) = false := silent (by omega)
  have yes := continuity hk both.1 (Or.inr both.2.1) (p := delay (read w x))
    (by simp [pulseUnion,rise.1,c]) (by simp [pulseUnion,rise.2])
  simp [pulseUnion,a,b] at yes

theorem different (hk : 3 ≤ k) (l : Short k (read w x)) (r : Short k (read w y))
    (both : Rich k (read w (unite x y))) : delay (read w x) % 3 ≠ delay (read w y) % 3 := by
  have rev := both
  rw [unites] at rev
  have near := soon hk l r both
  have other := soon hk r l rev
  have a := firstRise (visible r both)
  have b := firstRise (visible l rev)
  intro eq
  rw [show delay (read w x) = delay (read w y) by omega] at a
  exact Rise.conflict hk l r both a b

theorem bigger (w : Word n) (s : Five.sub x y) (p : Nat) (h : pulse (read w x) p = true) :
    pulse (read w y) p = true := by
  have eq : unite x y = y := by
    funext i
    have := s i
    simp [unite]; grind
  have both := pulseUnion w x y p
  simpa [eq,h] using both

theorem shared (hk : 3 ≤ k) (l : Short k (read w x)) (r : Short k (read w y))
    (both : Rich k (read w (unite x y))) (low : Short k (read w s))
    (left : Five.sub s x) (right : Five.sub s y) : true ∉ read w s := by
  intro yes
  have up := firstRise yes
  have next := (low.pair hk up).1
  exact Rise.conflict hk l r both
    (l.starts hk (bigger w left _ up.2) (bigger w left _ next))
    (r.starts hk (bigger w right _ up.2) (bigger w right _ next))

end Pinwheel.Collective.Colors
