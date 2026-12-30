import Pinwheel.Collective.TriangleMasks

/-! Allow three arbitrary local encoders and one arbitrary Boolean
function of the final count. No linearity of any of the four maps
is assumed. A code shorter than six can ignore trailing positions. -/
namespace Pinwheel.Collective.Triangle

def Code (e f g : Side) (decode : Nat → Bool) : Prop :=
  ∀ a b c, decode (weight (e a &&& f b &&& g c)) = tri a b c

def project (m : Mask) (f : Side) (a : M) := m &&& f a

def Injects (f : Side) := ∀ ⦃b c⦄, f b = f c → b = c

variable {e f g : Side} {d : Nat → Bool} {m x y : Mask} {a b c : M}

theorem cubeMem : x ∈ cube m ↔ m &&& x = x := by
  simp [cube, allMasks]

theorem subWeight (x y : Mask) : weight (x &&& y) ≤ weight x := by
  apply List.countP_mono_left
  simp [bit]; grind

theorem inCube (m : Mask) (f : Side) (b : M) : project m f b ∈ cube m := by
  rw [cubeMem, project, ← BitVec.and_assoc, BitVec.and_self]

theorem distinctMap {xs : List M} (inj : Injects f) (ok : xs.Nodup) :
    (xs.map f).Nodup := by
  exact List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) ok

theorem enough (inj : Injects (project m f)) : 4 ≤ weight m := by
  have p := distinctMap inj nodup
  have sub : matrices.map (project m f) ⊆ cube m := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact inCube m f b
  have n := p.length_le_of_subset sub
  rw [List.length_map, size, volume] at n
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp n

theorem onto {xs : List M} {ys : List Mask} (inj : Injects f)
    (ok : xs.Nodup) (sub : xs.map f ⊆ ys) (eq : xs.length = ys.length)
    (mem : y ∈ ys) : ∃ b ∈ xs, f b = y := by
  apply List.mem_map.mp
  apply Classical.byContradiction
  intro no
  have ext : y::xs.map f ⊆ ys := by simp [List.cons_subset, mem, sub]
  have n := (List.nodup_cons.mpr ⟨no, distinctMap inj ok⟩).length_le_of_subset ext
  simp [eq] at n; omega

theorem full (inj : Injects (project m f)) (four : weight m = 4) (mem : y ∈ cube m) :
    ∃ b, project m f b = y := by
  have sub : matrices.map (project m f) ⊆ cube m := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact inCube m f b
  obtain ⟨b, _, ok⟩ := onto inj nodup sub (by rw [size, volume, four]) mem
  exact ⟨b, ok⟩

theorem nondegenerate (eq : ∀ x, pair a x = pair b x) : a = b := by
  have same := congrArg dual (funext eq)
  simpa [recover] using same

theorem cyc (x y z : Mask) : x &&& y &&& z = y &&& z &&& x := by
  rw [BitVec.and_assoc, BitVec.and_comm x]

theorem Code.shift (h : Code e f g d) : Code f g e d := by
  intro x y z
  rw [← cyc (e z), h, rotate z]

theorem Code.projected (h : Code e f g d) (a b c : M) :
    d (weight (project (e a) f b &&& project (e a) g c)) = tri a b c := by
  unfold project
  rw [← BitVec.and_assoc, BitVec.and_comm _ (e a), ← BitVec.and_assoc, BitVec.and_self, h]

theorem Code.left (h : Code e f g d) (ok : a ∈ gl) :
    Injects (project (e a) f) := by
  intro x y same
  have eq : mul a x = mul a y := by
    apply nondegenerate
    intro c
    change tri a x c = tri a y c
    rw [← h.projected, ← h.projected, same]
  rw [← cancelLeft a x ok, eq, cancelLeft a y ok]

theorem Code.right (h : Code e f g d) (ok : a ∈ gl) :
    Injects (project (e a) g) := by
  intro x y same
  have eq : mul x a = mul y a := by
    apply nondegenerate
    intro b
    change tri x a b = tri y a b
    rw [rotate x, rotate y, ← h.projected, ← h.projected, same]
  rw [← cancelRight a x ok, eq, cancelRight a y ok]

theorem Code.injective (h : Code e f g d) : Injects e := by
  intro x y same
  apply h.shift.right (a := unit) (by decide)
  rw [project, project, same]

theorem Code.lit (h : Code e f g d) (ok : a ∈ gl) : 4 ≤ weight (e a) := by
  exact enough (h.left ok)

end Pinwheel.Collective.Triangle
