import Pinwheel.Collective.ProductSearch

/-! Symmetric necessary conditions for recovering the product from
an intersection, with the order of multiplication explicit. -/
namespace Pinwheel.Collective.Triangle.Search

abbrev Product := M → M → M

def Separates (op : Product) (p q : Side) : Prop :=
  ∀ ⦃a b c d⦄, p a &&& q b = p c &&& q d → op a b = op c d

def rankOne : List M := [1,2,3,4,5,8,10,12,15]

structure Regular (op : Product) : Prop where
  cancel : ∀ x ∈ gl, ∀ y z, op x y = op x z → y = z
  rank : ∀ x ∈ gl, ∀ y, op x y ∈ gl ↔ y ∈ gl
  small : ∀ x ∈ rankOne, ∀ v : M, gl.countP (fun y => op y x == v) ≤ 2

def rev (op : Product) (x y : M) := op y x

def labels (p : Side) := gl.map fun x => (p x).toNat

variable {op : Product} {p q : Side} {f g : Family} {a b : M} {x y : Nat}

theorem rankNine : rankOne.Nodup ∧ rankOne.length = 9 ∧ ∀ x ∈ rankOne, x ∉ gl := by
  decide +kernel

theorem pool : ∀ m : Mask, 4 ≤ weight m → m.toNat ∈ cols ∧ (light m.toNat → weight m = 4) := by
  decide +kernel

theorem Separates.swap (h : Separates op p q) : Separates (rev op) q p := by
  intro x y u v eq
  rw [BitVec.and_comm, BitVec.and_comm (q u)] at eq
  exact h eq

theorem Regular.projects (r : Regular op) (h : Separates op p q) (u : a ∈ gl) :
    Injects (project (p a) q) := by
  intro b c eq
  exact r.cancel a u b c (h eq)

theorem Regular.heavy (r : Regular op) (h : Separates op p q) (u : a ∈ gl) :
    4 ≤ weight (p a) := by
  exact enough (r.projects h u)

theorem Regular.injective (r : Regular op) (h : Separates op p q) : Injects q := by
  intro b c eq
  apply r.projects h (a := unit) (by decide)
  rw [project, project, eq]

theorem sixLabels (p : Side) : (labels p).length = 6 := by
  rw [labels, List.length_map, six]

theorem separateNat {l : List M} (u : Injects p) (nd : l.Nodup) :
    (l.map fun a => (p a).toNat).Nodup := by
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (u (BitVec.toNat_inj.mp eq))) nd

theorem unique (u : Injects p) : (labels p).Nodup := by
  exact separateNat u Triangle.distinct

theorem Regular.sub (r : Regular op) (h : Separates op p q) : labels p ⊆ cols := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact (pool _ (r.heavy h ha)).1

theorem noRemoval (nd : f.Nodup) : f.eraseDups = f := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.eraseDups_cons, (List.filter_eq_self.mpr ?_), ih (List.nodup_cons.mp nd).2]
    intro y hy
    simp
    exact fun e => (List.nodup_cons.mp nd).1 (e ▸ hy)

theorem projected {l : List M} (q : Side) (m : Mask) :
    hits m.toNat (l.map fun b => (q b).toNat) = l.map fun b => (project m q b).toNat := by
  simp [hits, List.map_map, Function.comp_def, project]

theorem Regular.chosen (r : Regular op) (h : Separates op p q) (u : a ∈ gl)
    (sorted : g.Perm (labels q)) : distinct g (p a).toNat := by
  have same := sorted.map (fun x => (p a).toNat &&& x)
  change (hits (p a).toNat g).Perm (hits (p a).toNat (labels q)) at same
  rw [labels, projected] at same
  have nd := same.symm.nodup (separateNat (r.projects h u) Triangle.distinct)
  rw [distinct, noRemoval nd, same.length_eq, List.length_map, six]
  rfl

theorem Regular.different (r : Regular op) (h : Separates op p q)
    (sub : f ⊆ labels p) (ne : x ≠ y) (hx : x ∈ labels q) (hy : y ∈ labels q) : apart f x y := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (sub hz)
  simp only [bne_iff_ne]
  intro eq
  rw [← BitVec.toNat_and, ← BitVec.toNat_and, BitVec.toNat_inj, BitVec.and_comm,
    BitVec.and_comm (q c)] at eq
  exact ne (by rw [r.projects h ha eq])

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem forward : Regular mul := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem backward : Regular (rev mul) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Pinwheel.Collective.Triangle.Search
