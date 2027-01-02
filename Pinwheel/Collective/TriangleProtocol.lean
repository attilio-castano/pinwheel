import Pinwheel.Collective.TriangleRank
import Pinwheel.Collective.CountWire

/-! Each leg supplies a fixed-length bitmap. Only the duration
of the aligned transfer enters the common decoding function. -/
namespace Pinwheel.Collective.Triangle

variable {k n a : Nat}

abbrev Encoder (k : Nat) := M → BitVec k

def pop (x : BitVec k) := (List.ofFn fun i : Fin k => x.getLsbD i.val).countP id

def joint (x y z : BitVec k) := pop (x &&& y &&& z)

def rows (x y z : BitVec k) : Duration.Rows 3 k :=
  fun i j => (if i = 0 then x else if i = 1 then y else z).getLsbD j.val

def stop (x y z : BitVec k) := 337 + 5*k + joint x y z

def Computes (e f g : Encoder k) (d : Nat → α) (target : M → M → M → α) :=
  ∀ x y z, d (stop (e x) (f y) (g z)) = target x y z

theorem widen (x : BitVec k) (le : k ≤ n) : pop (x.setWidth n) = pop x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  unfold pop
  rw [List.ofFn_add, List.countP_append]
  simp [show ∀ i : Fin k, i.val < k+j by intro i; omega, Fin.val_natAdd]

theorem widenJoint (x y z : BitVec k) (le : k ≤ n) :
    joint (x.setWidth n) (y.setWidth n) (z.setWidth n) = joint x y z := by
  simpa [joint] using widen (x &&& y &&& z) le

theorem count (x y z : BitVec k) :
    Duration.count (Duration.columns (rows x y z)) = joint x y z := by
  have eq (i : Fin k) : Duration.all (Duration.column (rows x y z) i) =
      (x &&& y &&& z).getLsbD i.val := by
    rw [Bool.eq_iff_iff]
    simp [Duration.all, Duration.column, rows, Fin.forall_fin_succ, and_assoc]
  unfold Duration.count Duration.columns joint pop
  erw [← List.countP_map (f := Duration.all) (p := id)]
  simp only [List.map_ofFn, Function.comp_def, eq]

theorem elapsed {u : Duration.Group 3 a 0 {}} {x y z : BitVec k}
    (h : Duration.Launch u 91 337 (Duration.columns (rows x y z))) (i : Fin 3) :
    Duration.Fell (u.node i) 91 (stop x y z) := by
  rw [stop, ← count]
  exact (Duration.cardinality h i).1

theorem wt : ∀ m, weight m = pop m := by
  decide +kernel

theorem parityMinimum {e f g : Encoder k} {d : Nat → Bool}
    (works : Computes e f g d tri) : 7 ≤ k := by
  apply Classical.byContradiction
  intro no
  have le : k ≤ 6 := by omega
  apply noSix (e := fun x => (e x).setWidth 6) (f := fun x => (f x).setWidth 6)
    (g := fun x => (g x).setWidth 6) (d := fun n => d (337+5*k+n))
  intro x y z
  rw [wt, ← show ∀ j l t : Mask, joint j l t = pop (j &&& l &&& t) by intros; rfl,
    widenJoint _ _ _ le]
  exact works x y z

/-- Sum the indicators of the eight possible triangles,
in order 000, 001, 010, 011, 100, 101, 110, 111. -/
def triangles (x y z : M) :=
  (x[0] && y[0] && z[0]).toNat + (x[0] && y[1] && z[2]).toNat +
  (x[1] && y[2] && z[0]).toNat + (x[1] && y[3] && z[2]).toNat +
  (x[2] && y[0] && z[1]).toNat + (x[2] && y[1] && z[3]).toNat +
  (x[3] && y[2] && z[1]).toNat + (x[3] && y[3] && z[3]).toNat

def left (x : M) : BitVec 8 :=
  BitVec.ofBoolListLE [x[0],x[0],x[1],x[1],x[2],x[2],x[3],x[3]]
def middle (x : M) : BitVec 8 :=
  BitVec.ofBoolListLE [x[0],x[1],x[2],x[3],x[0],x[1],x[2],x[3]]
def right (x : M) : BitVec 8 :=
  BitVec.ofBoolListLE [x[0],x[2],x[0],x[2],x[1],x[3],x[1],x[3]]

def cycle (i : Fin 3) (x : M) : BitVec 7 :=
  let v := x[1] ^^ x[3]
  let w := x[2] ^^ x[3]
  let t := x[1] ^^ w
  let u := x[0] ^^ t
  let out (p q r : Bool) : BitVec 7 := BitVec.ofBoolListLE [x[0],v,w,t,p,q,r]
  if i = 0 then out x[1] x[2] u else if i = 1 then out x[2] u x[1] else out u x[1] x[2]

def excess (k t : Nat) := t - (337+5*k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem check : ∀ x y z : M,
    tri x y z = odd (triangles x y z) ∧
    joint (left x) (middle y) (right z) = triangles x y z ∧
    odd (joint (cycle 0 x) (cycle 1 y) (cycle 2 z)) = tri x y z ∧
    joint (cycle 0 x) (cycle 1 y) (cycle 2 z) ≤ 6 := by
  decide +kernel

end Pinwheel.Collective.Triangle
