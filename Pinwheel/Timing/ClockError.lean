import Pinwheel.Timing.UsefulSkew

/-! Independent static phase errors, shared by all registers on one leaf.
Vertex zero is the fixed input/output reference. The bound is additional
to the uncertainty and common-path correction already in each edge.
All time quantities, including the error radius, are in the same units. -/
namespace Pinwheel.Timing.UsefulSkew

def radius (r : Int) (i : Nat) : Int := if i = 0 then 0 else r

def Bounded (r : Int) (d : Nat → Int) : Prop := ∀ i, -radius r i ≤ d i ∧ d i ≤ radius r i

def Edge.Robust (e : Edge) (x : Nat → Int) (r : Int) : Prop :=
  ∀ d, Bounded r d → e.Holds (fun i => x i + d i)

def Edge.charge (e : Edge) (r : Int) : Int :=
  if e.src = e.dst then 0 else radius r e.src + radius r e.dst

/-- For each edge the worst signs can occur together unless the phases
are shared. Different edges may have different worst assignments. -/
theorem Edge.robust_iff (e : Edge) (x : Nat → Int) {r : Int} (hr : 0 ≤ r) :
    e.Robust x r ↔ x e.dst + e.charge r ≤ x e.src + e.room := by
  let d (i : Nat) := if i = e.src then -radius r i else radius r i
  have hd : Bounded r d := by grind [Bounded, radius]
  grind [Robust, Holds, charge, Bounded]

/-- A uniform extra margin of twice the radius works for every kind of
path, including paths with just one or no moving ends. -/
theorem Edge.of_uniform (e : Edge) (x : Nat → Int) {r : Int} (hr : 0 ≤ r)
    (extra : x e.dst + 2*r ≤ x e.src + e.room) : e.Robust x r := by
  rw [robust_iff e x hr]
  grind [charge, radius]

/-- Each distinct internal pair needs the full two-sided margin. -/
theorem Edge.internal (e : Edge) (x : Nat → Int) {r : Int} (hr : 0 ≤ r)
    (a : e.src ≠ 0) (b : e.dst ≠ 0) (ab : e.src ≠ e.dst) :
    e.Robust x r ↔ x e.dst + 2*r ≤ x e.src + e.room := by
  simp [robust_iff e x hr, charge, radius, a, b, ab, Int.two_mul]

end Pinwheel.Timing.UsefulSkew
