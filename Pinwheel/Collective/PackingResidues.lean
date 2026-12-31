import Pinwheel.Collective.PackingBins

/-! Charge congruences and the observer list that fails on the next opening. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

def Free (D : List Nat) (w : List Bool) := ∀ d ∈ D, d ∣ w.count true + loss d w

def extra (D : List Nat) (w : List Bool) :=
  D.filter fun d => decide (¬ d ∣ w.count true + loss d w)

def Exact (D s : List Nat) (w : List Bool) :=
  ∀ d ∈ D, s.count d = loss d w

theorem Basis.congruent (h : Basis D L e) (valid : s ⊆ D) (hd : d ∈ D) :
    ∃ n, price e s = s.count d + d*n := by
  induction s
  · exact ⟨0,by simp⟩
  rename_i x s ih
  obtain ⟨mem,tail⟩ := List.cons_subset.mp valid
  obtain ⟨n,eq⟩ := ih tail
  rw [cons,eq,List.count_cons]
  by_cases same : x=d
  · subst x
    obtain ⟨m,p⟩ := h.self _ hd
    have := h.large _ hd
    exact ⟨m+n,by rw [Nat.mul_add]; simp; omega⟩
  obtain ⟨m,p⟩ := h.other d hd x mem same
  exact ⟨m+n,by simp [same,p,Nat.mul_add]; omega⟩

theorem Basis.common (h : Basis D L e) (valid : s ⊆ D) (exactBill : Exact D s w)
    (f : Free D w) : L ∣ w.count true + price e s := by
  apply (h.lcm _).mpr
  intro d hd
  obtain ⟨n,eq⟩ := h.congruent valid hd
  rw [eq,exactBill d hd,← Nat.add_assoc]
  exact Nat.dvd_add (f d hd) (Nat.dvd_mul_right _ _)

theorem extraValid (D : List Nat) (w : List Bool) : extra D w ⊆ D := by
  intro d hd
  exact (List.mem_filter.mp hd).1

theorem extraNonempty (busy : ¬Free D w) : extra D w ≠ [] := by
  intro empty
  apply busy
  intro d hd
  by_cases ok : d ∣ w.count true + loss d w
  · exact ok
  have bad : d ∈ extra D w := List.mem_filter.mpr ⟨hd,decide_eq_true ok⟩
  simp [empty] at bad

theorem Basis.exactGrant (h : Basis D L e) (exactBill : Exact D s w) :
    Exact D (s++extra D w) (w++[false]) := by
  intro d hd
  rw [List.count_append,exactBill d hd,update (h.pos d hd)]
  by_cases yes : d ∣ w.count true + loss d w
  · have absent : d ∉ extra D w := by simp [extra,yes]
    rw [List.count_eq_zero_of_not_mem absent,Nat.add_zero,unchanged.mpr yes]
  have pick : decide (¬d ∣ w.count true + loss d w) = true := decide_eq_true yes
  rw [extra,List.count_filter (p := fun x => decide (¬x ∣ w.count true + loss x w)) (a := d) pick,
    unitCount h.unique hd,step,if_neg yes]

theorem Basis.keep (h : Basis D L e) (f : Free D w) (hd : d ∈ D) :
    loss d (w++[false]) = loss d w := by
  rw [update (h.pos d hd),unchanged]
  exact f d hd

theorem Basis.freeMore (h : Basis D L e) (f : Free D w) : Free D (w++[false]) := by
  intro d hd
  rw [h.keep f hd]
  simpa using f d hd

theorem grantCap (le : j + m ≤ n) (free : L ∣ x+n) (shift : L ∣ m) :
    step L x j + m ≤ n := by
  rcases Nat.lt_or_eq_of_le le with lt|atCap
  · have := (move L x j).2
    omega
  rw [← atCap,← Nat.add_assoc] at free
  rw [unchanged.mpr ((Nat.dvd_add_iff_left shift).mpr free)]
  exact le

end Pinwheel.Collective.Packing
