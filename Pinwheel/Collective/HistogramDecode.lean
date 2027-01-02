import Pinwheel.Collective.HistogramOverlap

/-! A quotient is the imbalance of the two pools. Its remainder
is the number of disagreements. Use Euclidean division, including for losses. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}

def mix (n c e : Int) := 2*n*e - 2*(n-1)*c

def unpack (n g c e s d : Int) : Four :=
  let b := (s+d)/2
  let a := (s-d)/2
  let h := c-e+n*b-(n+1)*a
  ⟨h,b,a,g-h-s⟩

def recover (n g c e : Int) : Four :=
  let value := mix n c e
  unpack n g c e (value % first n) (value / first n)

theorem linear (n : Int) (v : Four) :
    mix n (dot (chargeC n 1) v) (dot (chargeE n 1) v) =
    v.b+v.a + first n * (v.b-v.a) := by
  dsimp [mix,dot,chargeC,chargeE,first]
  grind

theorem extract (n : Int) (ok : valid v g) :
    unpack n g (dot (chargeC n 1) v) (dot (chargeE n 1) v) (v.b+v.a) (v.b-v.a) = v := by
  have b : (v.b+v.a+(v.b-v.a))/2 = v.b := by omega
  have a : (v.b+v.a-(v.b-v.a))/2 = v.a := by omega
  have h : dot (chargeC n 1) v - dot (chargeE n 1) v + n * v.b - (n+1)*v.a = v.h := by
    dsimp [chargeC,chargeE,dot]
    grind
  unfold valid total at ok
  simp only [unpack,b,a,h]
  exact Four.ext rfl rfl rfl (show g-v.h-(v.b+v.a) = v.z by omega)

theorem decode (ok : valid v g) (fits : g < first n) :
    recover n g (dot (chargeC n 1) v) (dot (chargeE n 1) v) = v := by
  have bounds : 0 ≤ v.b+v.a ∧ v.b+v.a < first n := by unfold valid total at ok; omega
  rw [recover]
  simp only [linear,Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _
    (show first n ≠ 0 by omega),Int.emod_eq_of_lt bounds.1 bounds.2,
    Int.ediv_eq_zero_of_lt bounds.1 bounds.2,Int.zero_add]
  exact extract n ok

theorem budgets (ok : valid v g) (size : 2 ≤ n) :
    InBox ((n+1)*g) (dot (chargeC n 1) v) ∧ InBox (n*g) (dot (chargeE n 1) v) := by
  dsimp [InBox,dot,chargeC,chargeE]
  obtain ⟨rfl,h,b,a,z⟩ := ok
  have nh := Int.mul_nonneg (show 0 ≤ n-1 by omega) h
  have nb := Int.mul_nonneg (show 0 ≤ n by omega) b
  have na := Int.mul_nonneg (show 0 ≤ n by omega) a
  have nz := Int.mul_nonneg (show 0 ≤ n by omega) z
  unfold total
  grind

def read (n g p origin c e : Int) : Four :=
  recover n g ((n+1)*g+1-(c-origin)/p) (n*g+1-(e-c-5)/p)

theorem residue {p d : Int} (lo : 0 ≤ d) (hi : d < p) (b c : Int) :
    b - (d+p*(b-c))/p = c := by
  rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt lo hi]
  omega

theorem readout {p t c e u w : Int}
    (ok : valid v g) (fits : g < first n) (su : 0 ≤ u) (eu : u < p) (sw : 0 ≤ w) (ew : w < p)
    (l : c = t+u+p*((n+1)*g+1-dot (chargeC n 1) v))
    (r : e = c+5+w+p*(n*g+1-dot (chargeE n 1) v)) : read n g p t c e = v := by
  have lc : c-t = u+p*((n+1)*g+1-dot (chargeC n 1) v) := by omega
  have re : e-c-5 = w+p*(n*g+1-dot (chargeE n 1) v) := by omega
  rw [read,lc,re,residue su eu,residue sw ew]
  exact decode ok fits

end Pinwheel.Collective.Histogram
