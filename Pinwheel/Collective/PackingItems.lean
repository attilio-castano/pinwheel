import Pinwheel.Collective.RepairClosed

/-! A bill is a list containing one period label for each individual loss. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

def price (e : Nat → Nat) (s : List Nat) := (s.map e).sum

def Fits (L : Nat) (e : Nat → Nat) (bs : List (List Nat)) :=
  ∀ b ∈ bs, price e b < L

/-- A finite set of periods with explicit Chinese remainder certificates.
    The supplied multipliers must be the least positive representatives. -/
structure Basis (D : List Nat) (L : Nat) (e : Nat → Nat) : Prop where
  unique : D.Nodup
  whole : 0 < L
  pos : ∀ d ∈ D, 0 < d
  lcm : ∀ n, L ∣ n ↔ ∀ d ∈ D, d ∣ n
  large : ∀ d ∈ D, 3 ≤ e d
  small : ∀ d ∈ D, e d < L
  self : ∀ d ∈ D, d ∣ e d-1
  other : ∀ d ∈ D, ∀ x ∈ D, x ≠ d → d ∣ e x

@[simp] theorem nil : price e [] = 0 := by
  rfl

@[simp] theorem cons : price e (d :: s) = e d + price e s := by
  simp [price]

@[simp] theorem append : price e (s++t) = price e s + price e t := by
  simp [price]

theorem reorder (h : s.Perm t) : price e s = price e t := by
  induction h
  · rfl
  · simp_all
  · simp only [cons]; omega
  exact Eq.trans (by assumption) (by assumption)

theorem Basis.floor (h : Basis D L e) (valid : s ⊆ D) : 3*s.length ≤ price e s := by
  induction s
  · simp
  rename_i d s ih
  obtain ⟨a,b⟩ := List.cons_subset.mp valid
  have := h.large _ a
  have := ih b
  rw [List.length_cons,cons]
  omega

theorem subsetOfCounts (cover : ∀ d, s.count d ≤ t.count d) : ∃ r, t.Perm (s++r) := by
  induction s generalizing t
  · exact ⟨t,List.Perm.refl _⟩
  rename_i d s ih
  have mem : d ∈ t := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by simp) (cover d))
  have rest : ∀ x, s.count x ≤ (t.erase d).count x := by
    intro x
    have := cover x
    rw [List.count_cons] at this
    rw [List.count_erase]
    omega
  obtain ⟨r,p⟩ := ih rest
  exact ⟨r,(List.perm_cons_erase mem).trans (.cons _ p)⟩

theorem Basis.compare (h : Basis D L e) (valid : t ⊆ D) (cover : ∀ d, s.count d ≤ t.count d) :
    price e s ≤ price e t ∧ (price e t ≤ price e s → s.Perm t) := by
  obtain ⟨r,p⟩ := subsetOfCounts cover
  have small := h.floor (List.append_subset.mp (p.symm.subset.trans valid)).2
  rw [reorder p,append]
  refine ⟨by omega,?_⟩
  intro le
  have z : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [z,List.append_nil] at p
  exact p.symm

theorem unitCount (unique : D.Nodup) (hd : d ∈ D) : D.count d = 1 := by
  induction D
  · simp at hd
  rename_i x D ih
  obtain ⟨a,b⟩ := List.nodup_cons.mp unique
  rcases List.mem_cons.mp hd with rfl|mem
  · simp [List.count_eq_zero_of_not_mem a]
  have ne : x ≠ d := by intro eq; exact a (eq.symm ▸ mem)
  simp [ih b mem,ne]

end Pinwheel.Collective.Packing
