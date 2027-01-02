import Pinwheel.Collective.StandingsChanges

/-! Agreement of the more significant bits. Distance r is the number of low bits ignored. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}
variable {us vs : List (Field ι)}
variable {β : Type} {emit : β → List (Column ι)} {price : β → Nat → Nat} {ls : List β}

def agree (x y r : Nat) := x/2^r == y/2^r

open Radix (value fits)

variable {ps qs : List Bool}

theorem combined : value (ps++qs) = 2^qs.length * value ps + value qs := by
  induction ps
  · simp [value]
  rename_i p ps ih
  rw [List.cons_append,value,value,ih,List.length_append,Nat.pow_add,Nat.mul_add,Nat.add_assoc]
  simp [Nat.mul_left_comm,Nat.mul_comm]

theorem trim : value (ps++qs) / 2^qs.length = value ps := by
  rw [combined,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (fits qs),Nat.add_zero]

theorem highScore : score (xs++ys) i / 2^ys.length = score xs i := by
  simpa [score,bits] using trim (ps:=bits xs i) (qs:=bits ys i)

theorem highBest : best g c s (xs++ys) / 2^ys.length = best g c s xs := by
  have e := trim (ps:=answers g c s xs) (qs:=answers g c (result g c s xs).finish ys)
  rw [size] at e
  simpa [best,answers,result,scan,Duplex.concat,Duplex.chain] using e

theorem compared (hi : Member g c i) (l : Live s i) :
    Live (result g c s xs).finish i ↔
      agree (score (xs++ys) i) (best g c s (xs++ys)) ys.length = true := by
  simp [tied hi,l,agree,highScore,highBest]

theorem wide (hx : x < 2^d) (hy : y < 2^d) (h : d ≤ n) : agree x y n = true := by
  have z : 2^d ≤ 2^n := Nat.pow_le_pow_right (by decide) h
  simp [agree,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx z),Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hy z)]

theorem oneValue (h : (ps.any fun b => !b) = false) : value ps + 1 = 2^ps.length := by
  induction ps
  · rfl
  rename_i b ps ih
  have a : b = true ∧ (ps.any fun b => !b) = false := by simpa using h
  specialize ih a.2
  simp [value,a.1,Nat.pow_succ]
  omega

theorem ceiling (z : hasZero vs i = false) (lo : label (us++vs) i ≤ y)
    (e : agree (label (us++vs) i) y vs.length = true) : y = label (us++vs) i := by
  have add : label (us++vs) i = 2^vs.length * label us i + label vs i := by
    simp [label,combined]
  have top : label vs i + 1 = 2^vs.length := by
    simpa [label] using oneValue (ps:=vs.map fun b => b i) (by simpa [hasZero] using z)
  have bound : y / 2^vs.length < label us i + 1 := by
    rw [agree,beq_iff_eq] at e
    rw [←e,add,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (label_fit vs i)]
    omega
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.succ_mul,Nat.mul_comm (label us i)] at bound
  omega

end Pinwheel.Collective.Standings
