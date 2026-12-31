import Pinwheel.Collective.TallyMasks

/-! Two explicit schedules. Indices are zero based. Reserve a final blank separately. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {n g d : Int} {w : List (Bool × Bool)} {m k i : Nat}

def A : Mask := (true,false)
def B : Mask := (false,true)
def U : Mask := (true,true)
def H : Mask → Bool := join Prod.fst Prod.snd

def run (b : Mask) : Nat → List Mask → List Mask
  | 0, w => w
  | m+1, w => A :: b :: run b m w

def rows (k m : Nat) := run U k (run B m [])

def short (n : Nat) := B :: A :: U :: rows 0 (n-2)
def long (n d : Nat) := A :: A :: rows (d-1) (n-d)

def Prices (k m : Int) (w : List Mask) :=
  (w.length : Int) = 2*m ∧
  C (w.map H) = 2*m ∧ Y (w.map H) = m ∧ Y (w.map H).tail = m ∧
  C (w.map Prod.snd) = m ∧ Y (w.map Prod.snd) = m ∧ Y (w.map Prod.snd).tail = m ∧
  C (w.map Prod.fst) = k+m ∧ Y (w.map Prod.fst) = m

theorem Prices.add (r : Prices d n w) (b : Bool) :
    Prices (d+b.toNat) (n+1) (A :: (b,true) :: w) := by
  unfold Prices at *
  have h (t : Bool) : H (t,true) = true := by cases t <;> rfl
  have a : H A = true := rfl
  simp only [List.length_cons,Int.natCast_add,Int.natCast_one,List.map_cons,h,a]
  cases b <;> simp [A,trueY] <;> omega

theorem initial (m : Nat) : Prices 0 m (run B m []) := by
  induction m
  · unfold Prices
    decide
  rename_i m ih
  rw [run,Int.natCast_succ]
  exact ih.add false

theorem prices (k m : Nat) : Prices k ((k : Int)+m) (rows k m) := by
  unfold rows
  induction k
  · simpa [run] using initial m
  rename_i k ih
  rw [run,Int.natCast_succ,show (k : Int)+1+m = k+m+1 by omega]
  exact ih.add true

theorem shortFees (size : 3 ≤ m) :
    (short m).length+1 = 2*m ∧ bill X (short m) = shortX m ∧ bill Y (short m) = shortY m := by
  have p := prices 0 (m-2)
  unfold Prices at p
  have hb : H B = true := rfl
  have ha : H A = true := rfl
  have hu : H U = true := rfl
  unfold short bill shortX shortY
  change _ ∧ Four.mk (X (List.map H _)) _ _ _ = _ ∧ Four.mk (Y (List.map H _)) _ _ _ = _
  simp only [X,List.map_cons,hb,ha,hu,Four.mk.injEq]
  simp [A,B,U,trueY]
  omega

theorem longFees (lo : 1 ≤ k) (hi : k ≤ m) :
    (long m k).length = 2*m ∧ bill X (long m k) = longX m k ∧ bill Y (long m k) = longY m := by
  have p := prices (k-1) (m-k)
  unfold Prices at p
  have ha : H A = true := rfl
  unfold long bill longX longY
  change _ ∧ Four.mk (X (List.map H _)) _ _ _ = _ ∧ Four.mk (Y (List.map H _)) _ _ _ = _
  simp only [X,List.map_cons,ha,Four.mk.injEq]
  simp [A,trueY]
  omega

end Pinwheel.Collective.Tally
