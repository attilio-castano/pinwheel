import Pinwheel.Collective.HistogramSpread

/-! Total charges compose for arbitrary calendars. Assume the
stated two interval equations at readout, retaining the first residue. -/
namespace Pinwheel.Collective.Histogram

open Cycle

variable {n p q t r l i k δ : Nat} {x : Slot} {xs : List Slot}

def leftWord (n p δ : Nat) (xs : List Slot) := xs.flatMap (cDelay n p δ)
def rightWord (n p δ : Nat) (xs : List Slot) := xs.flatMap (eDelay n p δ)

theorem leftWord.total (size : 2 ≤ n) (date : δ < p) (xs : List Slot) :
    (leftWord n p δ xs).length = span n p*xs.length ∧
    (hits p 0 (leftWord n p δ xs) : Int) = dot (chargeC n 1) (bins xs) ∧
    act p (leftWord n p δ xs) 0 = 0 := by
  induction xs
  · simp [leftWord,bins,hits,dot,show (0 : Four) = ⟨0,0,0,0⟩ from rfl]
  rename_i x xs ih
  obtain ⟨len,price,endAt⟩ := cShift size date x
  unfold leftWord at ih
  simp only [leftWord,List.flatMap_cons,List.length_append,len,hits_append,Int.natCast_add,
    append,price,endAt,bins,dot_add,List.length_cons,Nat.mul_succ,ih.1,ih.2.1,ih.2.2]
  exact ⟨Nat.add_comm _ _,trivial,trivial⟩

theorem rightWord.total (size : 2 ≤ n) (date : δ < p) (xs : List Slot) (ready : q ≤ δ) :
    (rightWord n p δ xs).length = span n p*xs.length ∧
    (hits p q (rightWord n p δ xs) : Int) = dot (chargeE n 1) (bins xs) ∧
    act p (rightWord n p δ xs) q ≤ δ := by
  induction xs generalizing q
  · simp [rightWord,bins,hits,dot,show (0 : Four) = ⟨0,0,0,0⟩ from rfl,ready]
  rename_i x xs ih
  obtain ⟨len,price,endAt⟩ := eShift size date x (q := q)
    (Nat.le_trans ready (Nat.le_of_lt (spread size date).1))
  specialize ih endAt
  unfold rightWord at ih
  simp only [rightWord,List.flatMap_cons,List.length_append,len,hits_append,Int.natCast_add,
    append,price,bins,dot_add,List.length_cons,Nat.mul_succ,ih.1,ih.2.1]
  exact ⟨Nat.add_comm _ _,trivial,ih.2.2⟩

theorem phasePrices {t c e w : Int} (size : 2 ≤ n) (date : δ < p)
    (ok : (xs.length : Int) < p*first n) (label : (δ : Int) = digit n p (bins xs))
    (lo : 0 ≤ w) (hi : w < p)
    (one : c = t+δ+p*(((n : Int)+1)*xs.length+1-hits p 0 (leftWord n p δ xs)))
    (two : e = c+5+w+p*((n : Int)*xs.length+1-hits p 0 (rightWord n p δ xs))) :
    readPhase n xs.length p t c e = bins xs := by
  rw [(leftWord.total size date xs).2.1] at one
  rw [(rightWord.total size date xs (Nat.zero_le _)).2.1] at two
  exact readPhase_eq (by omega) (by omega) (census xs) ok label lo hi one two

end Pinwheel.Collective.Histogram
