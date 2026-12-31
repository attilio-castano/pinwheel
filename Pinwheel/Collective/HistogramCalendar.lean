import Pinwheel.Collective.HistogramDecode
import Pinwheel.Collective.HistogramWindow

/-! Concatenating arbitrarily many slots accumulates exactly two
linear prices. The first guard has no carry and the second has at most two. -/
namespace Pinwheel.Collective.Histogram

open Cycle

variable {n q i : Nat} {s : Skew} {x : Slot} {xs : List Slot}

def bin : Slot → Four
  | (true,true) => ⟨1,0,0,0⟩
  | (false,true) => ⟨0,1,0,0⟩
  | (true,false) => ⟨0,0,1,0⟩
  | (false,false) => ⟨0,0,0,1⟩

def bins : List Slot → Four
  | [] => 0
  | x::xs => bin x + bins xs

def cx (n : Nat) (s : Skew) (xs : List Slot) := xs.flatMap (cTrace n s)
def ex (n : Nat) (s : Skew) (xs : List Slot) := xs.flatMap (eTrace n s)

theorem dot_add (x a b : Four) : dot x (a+b) = dot x a + dot x b := by
  change x.h*(a.h+b.h)+x.b*(a.b+b.b)+x.a*(a.a+b.a)+x.z*(a.z+b.z) = _
  simp only [dot,Int.mul_add]
  omega

theorem census (xs : List Slot) : valid (bins xs) xs.length := by
  induction xs
  · exact ⟨rfl,by decide,by decide,by decide,by decide⟩
  rename_i x xs ih
  rcases x with ⟨a,b⟩
  unfold valid total at ih ⊢
  rw [bins,List.length_cons,Int.natCast_add]
  change (bin (a,b)).h+(bins xs).h + ((bin (a,b)).b+(bins xs).b) +
    ((bin (a,b)).a+(bins xs).a) + ((bin (a,b)).z+(bins xs).z) = _ ∧
    0 ≤ (bin (a,b)).h+(bins xs).h ∧ 0 ≤ (bin (a,b)).b+(bins xs).b ∧
    0 ≤ (bin (a,b)).a+(bins xs).a ∧ 0 ≤ (bin (a,b)).z+(bins xs).z
  cases a <;> cases b <;> dsimp [bin] <;> omega

theorem cSlot (h : 2 ≤ n) (s : Skew) (x : Slot) :
    (hits 4 0 (cTrace n s x) : Int) = dot (chargeC n 1) (bin x) := by
  rw [(cPaid h s x).1]
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> simp [chargeC,dot,bin] <;> omega

theorem eSlot (h : 2 ≤ n) (s : Skew) (x : Slot) (small : q ≤ 2) :
    (hits 4 q (eTrace n s x) : Int) = dot (chargeE n 1) (bin x) := by
  rw [(ePaid h s x small).1]
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> simp [chargeE,dot,bin] <;> omega

theorem cTotal (h : 2 ≤ n) (s : Skew) (xs : List Slot) :
    (hits 4 0 (cx n s xs) : Int) = dot (chargeC n 1) (bins xs) ∧
    act 4 (cx n s xs) 0 = 0 ∧ (cx n s xs).length = period n * xs.length := by
  induction xs
  · simp [cx,bins,hits,dot,show (0 : Four) = ⟨0,0,0,0⟩ from rfl]
  rename_i x xs ih
  have paid := (cPaid h s x).2
  simp only [cx,List.flatMap_cons,hits_append,append,Int.natCast_add,cSlot h s x,
    List.length_cons,List.length_append,cLong h,bins,dot_add,Nat.mul_add,Nat.mul_one,paid]
  unfold cx at ih
  rw [ih.1,ih.2.1]
  omega

theorem eTotal (h : 2 ≤ n) (s : Skew) (xs : List Slot) (small : q ≤ 2) :
    (hits 4 q (ex n s xs) : Int) = dot (chargeE n 1) (bins xs) ∧
    act 4 (ex n s xs) q ≤ 2 ∧ (ex n s xs).length = period n * xs.length := by
  induction xs generalizing q
  · simp [ex,bins,hits,dot,show (0 : Four) = ⟨0,0,0,0⟩ from rfl,small]
  rename_i x xs ih
  have paid := (ePaid h s x small).2
  specialize ih paid
  simp only [ex,List.flatMap_cons,hits_append,append,Int.natCast_add,eSlot h s x small,
    List.length_cons,List.length_append,eLong h,bins,dot_add,Nat.mul_add,Nat.mul_one]
  unfold ex at ih
  rw [ih.1]
  omega

end Pinwheel.Collective.Histogram
