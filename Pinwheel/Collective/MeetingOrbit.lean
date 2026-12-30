import Pinwheel.Collective.CrossingLocal

/-! Circular memory coordinates. One invariant residue class per pair
of stationary taps. Within a class every address occurs exactly once. -/
namespace Pinwheel.Collective.Meeting

open Crossing
open Classical

variable {m n t f j k i a b h l d r s : Nat}

def addr (t : Nat) (i : Fin n) : Fin n :=
  ⟨(i.val+t)%n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem strip (c : Nat) (eq : (a+c)%n = (b+c)%n) : a%n = b%n := by
  obtain ⟨u,v,e⟩ := Nat.mod_eq_mod_iff.mp eq; exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem addr.zero (x : Fin m) : addr 0 x = x := by
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem addr.add (x : Fin m) (t f : Nat) : addr t (addr f x) = addr (f+t) x := by
  apply Fin.ext; simp [addr,Nat.mod_add_mod,Nat.add_assoc]

theorem addr.inj (t : Nat) : Function.Injective (addr (n := m) t) := by
  intro x y e; apply Fin.ext
  have same : x.val%m = y.val%m := strip t (congrArg Fin.val e)
  rwa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at same

theorem onto {A B : Type} {v : List A} {w : List B}
    (nodup : v.Nodup) (all : ∀ y, y ∈ w) (size : w.length ≤ v.length)
    {f : A → B} (inj : Function.Injective f) (y : B) : ∃ x, f x = y := by
  apply Classical.byContradiction; intro none
  have no : y ∉ v.map f := by intro inside; obtain ⟨x,_,eq⟩ := List.mem_map.mp inside; exact none ⟨x,eq⟩
  have source := image (f := f) nodup (fun _ _ _ _ => @inj _ _)
  have more := (List.nodup_cons.mpr ⟨no,source⟩).length_le_of_subset (l₂ := w) (fun {_} _ => all _)
  simp only [List.length_cons,List.length_map] at more; omega

theorem addr.reaches (t : Nat) (x : Fin m) : ∃ i, addr t i = x := by
  exact onto (List.nodup_finRange m) List.mem_finRange (Nat.le_refl _) (inj t) x

def Class (x : Fin m) (y : Fin n) (c : Fin (m.gcd n)) :=
  (x.val+c.val)%(m.gcd n) = y.val%(m.gcd n)

abbrev Ticket (m n : Nat) := Fin (m.gcd n) × Fin (m.lcm n)

variable [NeZero m] [NeZero n]

def spot (z : Ticket m n) : Fin m × Fin n :=
  (Fin.ofNat m z.2.val, Fin.ofNat n (z.2.val+z.1.val))

omit [NeZero m] [NeZero n] in
theorem Class.unique {x : Fin m} {y : Fin n} {u v} (one : Class x y u) (two : Class x y v) :
    u = v := by
  unfold Class at one two
  have eq := strip x.val (a := u.val) (b := v.val) (n := m.gcd n) (by rw [Nat.add_comm u.val,Nat.add_comm v.val,one,two])
  apply Fin.ext; rwa [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at eq

omit [NeZero m] [NeZero n] in
theorem Class.move (t : Nat) (x : Fin m) (y : Fin n) (c) :
    Class (addr t x) (addr t y) c ↔ Class x y c := by
  unfold Class; change ((x.val+t)%m+c.val)%(m.gcd n) = ((y.val+t)%n)%(m.gcd n) ↔ _
  have left := Nat.mod_mod_of_dvd (x.val+t) (Nat.gcd_dvd_left m n)
  have use := Nat.add_mod_eq_add_mod_right c.val left
  rw [use,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
  rw [Nat.add_right_comm]
  exact ⟨strip t,Nat.add_mod_eq_add_mod_right t⟩

theorem spot.classify (z : Ticket m n) :
    Class (spot z).1 (spot z).2 z.1 := by
  change (z.2.val%m+z.1.val)%(m.gcd n) = ((z.2.val+z.1.val)%n)%(m.gcd n)
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
  exact Nat.add_mod_eq_add_mod_right _ (Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _))

omit [NeZero m] [NeZero n] in
theorem pair.le (small : a < m.lcm n)
    (one : a%m = b%m) (two : a%n = b%n) : a ≤ b := by
  have diff : m.lcm n ∣ a-b := Nat.lcm_dvd
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq one))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq two))
  exact Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt diff (by omega))

theorem spot.inj : Function.Injective (spot (m := m) (n := n)) := by
  intro x y eq
  have first := classify x; rw [eq] at first
  have same : x.1 = y.1 := first.unique (classify y)
  have a : x.2.val%m = y.2.val%m := congrArg (fun z => z.1.val) eq
  have b : (x.2.val+x.1.val)%n = (y.2.val+y.1.val)%n := congrArg (fun z => z.2.val) eq
  rw [same] at b; have c := strip _ b
  exact Prod.ext same (Fin.ext (Nat.le_antisymm (pair.le x.2.isLt a c) (pair.le y.2.isLt a.symm c.symm)))

theorem spot.complete (x : Fin m) (y : Fin n) : ∃ z, spot z = (x,y) := by
  refine onto (grid.unique (List.nodup_finRange (m.gcd n)) (List.nodup_finRange (m.lcm n)))
    (w := grid (List.finRange m) (List.finRange n)) ?_ ?_ inj _
  · exact fun ⟨a,b⟩ => grid.mem.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩
  simp [grid.length,Nat.gcd_mul_lcm]

end Pinwheel.Collective.Meeting
