import Pinwheel.Collective.HistogramCapacity

/-! Two exclusive tests count opposite differences. Give one side
n+1 and the other n. Losing just one match per side is especially useful. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}

def chargeC (n j : Int) : Four := ⟨n+1-j,0,n+1,0⟩
def chargeE (n j : Int) : Four := ⟨n-j,n,0,0⟩

def first (n : Int) := 2*n*n-1
def witness (n : Int) : Four := ⟨(n+1)*n,1-n*n,-(n*n),n*n-n-1⟩

theorem witness_kernel (n : Int) : Kernel (chargeC n 1) (chargeE n 1) (witness n) := by
  dsimp [Kernel,dot,total,chargeC,chargeE,witness]
  grind

theorem witness_mass (size : 2 ≤ n) : mass (witness n) = first n := by
  have a := Int.mul_le_mul size size (by decide) (by omega)
  have b := Int.mul_le_mul_of_nonneg_right size (show 0 ≤ n by omega)
  dsimp [witness,mass,total,positive,first]
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc]
  omega

theorem overlap (lt : g < first n) : Unique (chargeC n 1) (chargeE n 1) g := by
  apply Sharp.unique
  rintro v ⟨bal,l,r⟩ fits
  have small := (extremes bal fits).2
  dsimp [dot,chargeC,chargeE] at l r
  unfold total at bal
  have eq : v.h + v.z = first n * (v.b-v.a) := by unfold first; grind
  have d := quiet small lt eq
  rw [d,Int.mul_zero] at eq
  apply zero.mpr
  grind

theorem overlapExact (size : 2 ≤ n) :
    Unique (chargeC n 1) (chargeE n 1) g ↔ g < first n := by
  refine ⟨?_,overlap⟩
  intro h
  have mass := witness_mass size
  have big := Int.mul_le_mul size size (by decide) (by omega)
  apply Classical.byContradiction
  intro no
  have eq := h.sharp _ (witness_kernel n) (by omega)
  rw [eq] at mass
  change (0 : Int) = 2*n*n-1 at mass
  rw [Int.mul_assoc] at mass
  omega

theorem feasible (size : 0 ≤ g) (le : g ≤ 1985) :
    Fits (chargeC 32 1) g ∧ Fits (chargeE 32 1) g ∧ Unique (chargeC 32 1) (chargeE 32 1) g := by
  refine ⟨?_,?_,overlap (show g < 2047 by omega)⟩
  all_goals dsimp [Fits,chargeC,chargeE]
  all_goals omega

theorem single (size : 0 ≤ g) :
    (∃ x y, Fits x g ∧ Fits y g ∧ Unique x y g) ↔ g ≤ 1985 := by
  constructor
  · rintro ⟨x,y,l,r,ok⟩
    exact impossible l r ok
  exact fun le => ⟨_,_,feasible size le⟩

end Pinwheel.Collective.Histogram
