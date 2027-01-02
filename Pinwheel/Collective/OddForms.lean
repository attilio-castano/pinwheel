import Pinwheel.Collective.Interaction

/-! Expand a single linear form on the product of three matrices.
Use four terms for a singular coefficient matrix, seven otherwise.
The orientation of every edge is fixed in cycle order here. -/
namespace Pinwheel.Collective.Interaction.Odd

open Triangle

variable {m x y z : M} {r : Nat}

def transpose (m : M) := pack m[0] m[2] m[1] m[3]
def dot (m x : M) := pair (transpose m) x

abbrev Triple := M × M × M
def basic : List Triple :=
  [(1,1,1), (10,10,10), (12,12,12), (14,14,14), (2,4,15), (4,15,2), (15,2,4)]

def seven (m : M) := basic.map fun t => (mul m t.1, t.2)

def l₀ (m : M) := pack (m[0] || m[1]) false (m[2] || m[3]) false
def l₁ (m : M) := l₀ m <<< 1
def r₀ (m : M) := pack (m[0] || m[2]) (m[1] || m[3]) false false
def r₁ (m : M) := r₀ m <<< 2

def four (m : M) : List Triple :=
  [(l₀ m,1,r₀ m), (l₀ m,2,r₁ m), (l₁ m,4,r₀ m), (l₁ m,8,r₁ m)]

def expand (m : M) := if m ∈ gl then seven m else four m

def test (x y z : M) (t : Triple) :=
  dot t.1 x && dot t.2.1 y && dot t.2.2 z

def total (l : List Triple) (x y z : M) := odd (l.countP (test x y z))

def middleForm (m x z : M) := mul (mul (transpose x) m) (transpose z)

def outer (u v w t : Bool) := pack (u && w) (u && t) (v && w) (v && t)

set_option maxRecDepth 13000
set_option maxHeartbeats 6000000

theorem composition : ∀ x y : M, transpose (mul x y) = mul (transpose y) (transpose x) := by
  decide +kernel

theorem twice : ∀ x, transpose (transpose x) = x := by
  decide +kernel

theorem counts : ∀ m, (expand m).length = 4 + 3*(decide (m ∈ gl)).toNat ∧
    (expand m).countP (fun t => decide (t.1 ∈ gl)) = (decide (m ∈ gl)).toNat := by
  decide +kernel

theorem coefficient : ∀ (u v w t : Bool) (y : M),
    dot (outer u v w t) y =
      ((u && y[0] && w) ^^ (u && y[1] && t) ^^ (v && y[2] && w) ^^ (v && y[3] && t)) := by
  decide +kernel

theorem assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := by
  decide +kernel

theorem factor : ∀ m, m ∉ gl → ∀ x z,
    middleForm m x z = outer (dot (l₀ m) x) (dot (l₁ m) x) (dot (r₀ m) z) (dot (r₁ m) z) := by
  decide +kernel

end Pinwheel.Collective.Interaction.Odd
