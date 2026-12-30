import Pinwheel.Collective.Duration

/-! Two vertices per part, one square adjacency matrix per owner.
A nibble stores a, b, c, d in row-major order from least significant bit.
We use the trace pairing on matrices over the field with two elements. -/
namespace Pinwheel.Collective.Triangle

abbrev M := BitVec 4

def pack (a b c d : Bool) : M :=
  BitVec.ofNat 4 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)

def unit : M := 9
def gl : List M := [6,7,9,11,13,14]
def matrices : List M := (List.finRange 16).map BitVec.ofFin

def mul (x y : M) : M := pack
  ((x[0] && y[0]) ^^ (x[1] && y[2])) ((x[0] && y[1]) ^^ (x[1] && y[3]))
  ((x[2] && y[0]) ^^ (x[3] && y[2])) ((x[2] && y[1]) ^^ (x[3] && y[3]))

def adj (x : M) := pack x[3] x[1] x[2] x[0]

def pair (x y : M) :=
  (x[0] && y[0]) ^^ (x[1] && y[2]) ^^ (x[2] && y[1]) ^^ (x[3] && y[3])

def tri (x y z : M) := pair (mul x y) z

variable {a b c u v w : M}

def dual (f : M → Bool) := pack (f 1) (f 4) (f 2) (f 8)

def support (u : M) := gl.countP (pair u)

-- The ground sets have 16 elements. These checks reduce only
-- identities of at most three matrices. They do not enumerate
-- protocols or appeal to compiled or native decision procedures.
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem nodup : matrices.Nodup := by
  decide +kernel

theorem size : matrices.length = 16 := by
  decide +kernel

theorem distinct : gl.Nodup := by
  decide +kernel

theorem six : gl.length = 6 := by
  decide +kernel

theorem listed : ∀ a : M, a ∈ matrices := by
  decide +kernel

theorem idLeft : ∀ a : M, mul unit a = a := by
  decide +kernel

theorem idRight : ∀ a : M, mul a unit = a := by
  decide +kernel

theorem mulZero : ∀ a : M, mul a 0 = 0 := by
  decide +kernel

theorem zeroPair : ∀ a : M, pair 0 a = false := by
  decide +kernel

theorem pairZero : ∀ a : M, pair a 0 = false := by
  decide +kernel

theorem cancelLeft : ∀ a b : M, a ∈ gl → mul (adj a) (mul a b) = b := by
  decide +kernel

theorem cancelRight : ∀ a b : M, a ∈ gl → mul (mul b a) (adj a) = b := by
  decide +kernel

theorem recover : ∀ a, dual (pair a) = a := by
  decide +kernel

theorem twice : ∀ a b, a ∈ gl → b ∈ gl → ∀ t : Bool,
    ∃ c ∈ gl, ∃ z ∈ gl, c ≠ z ∧ tri a b c ≠ t ∧ tri a b z ≠ t := by
  decide +kernel

theorem limit : ∀ u, support u ≤ 4 := by
  decide +kernel

theorem maximal : ∀ u v, support u = 4 → (∀ x ∈ gl, pair u x → pair v x) → u = v := by
  decide +kernel

theorem through : ∀ u v, pair u (adj v) = pair (adj u) v := by
  decide +kernel

theorem collapse : ∀ w v, support w = 4 → mul (adj (mul w v)) w = 0 := by
  decide +kernel

theorem rotate : ∀ x y z, tri x y z = tri y z x := by
  decide +kernel

theorem linear : ∀ a b c, pair a (b ^^^ c) = (pair a b ^^ pair a c) := by
  decide +kernel

end Pinwheel.Collective.Triangle
