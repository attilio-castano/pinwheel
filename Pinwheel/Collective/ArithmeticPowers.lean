import Pinwheel.Collective.ArithmeticMotion

/-! Repetition and the two uniform price changes. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}
variable {k l : Nat} {d e : Bool → Int} {t : Bool}

def uniform (d : Bool → Int) : Motion := ⟨id,⟨fun s _ => d s⟩⟩

def power (a : Motion) : Nat → Motion
  | 0 => uniform (fun _ => 0)
  | k+1 => follow (power a k) a

theorem Commutes.symm (h : Commutes a b) : Commutes b a := by
  exact Eq.symm h

theorem Commutes.point (h : Commutes a b) (i : Digit) : b.dest (a.dest i) = a.dest (b.dest i) := by
  exact congrArg (fun m => m.dest i) h

theorem Commutes.bill (h : Commutes a b) (t i) :
    a.fee t i + b.fee t (a.dest i) = b.fee t i + a.fee t (b.dest i) := by
  exact congrArg (fun m => m.fee t i) h

theorem Commutes.seq (p : Commutes a b) (q : Commutes a c) : Commutes a (follow b c) := by
  unfold Commutes at *
  rw [← assoc,p,assoc,q,assoc]

theorem constant (a : Motion) (d : Bool → Int) : Commutes a (uniform d) := by
  refine Motion.ext rfl ?_
  ext s q
  simp [follow,uniform,Int.add_comm]

@[simp] theorem baseLeft (a : Motion) : follow (power a 0) a = a := by
  refine Motion.ext rfl ?_
  ext s q
  simp [follow,power,uniform]

@[simp] theorem baseRight (a : Motion) : follow a (power a 0) = a := by
  refine Motion.ext rfl ?_
  ext s q
  simp [follow,power,uniform]

theorem power_add (a : Motion) (k l : Nat) :
    power a (k+l) = follow (power a k) (power a l) := by
  induction l
  · refine Motion.ext rfl ?_
    ext s q
    simp [follow,power,uniform]
  rename_i l ih
  rw [← Nat.add_assoc,power,ih,power,assoc]

theorem Commutes.repeated (p : Commutes a b) (k : Nat) : Commutes a (power b k) := by
  induction k
  · exact constant _ _
  rename_i k ih
  exact ih.seq p

theorem powers (a : Motion) (k l : Nat) : Commutes (power a k) (power a l) := by
  unfold Commutes
  rw [← power_add,← power_add,Nat.add_comm]

theorem power_inj (ok : Function.Injective a.dest) (k : Nat) :
    Function.Injective (power a k).dest := by
  induction k
  · exact fun _ _ h => h
  rename_i k ih
  exact ok.comp ih

theorem amount (ok : Function.Injective a.dest) (k : Nat) (t : Bool) :
    (power a k).fee.sum t = (k : Int) * a.fee.sum t := by
  induction k
  · simp [power,uniform,Fee.sum]
  rename_i k ih
  rw [power,follow,Fee.sum_add,Five.through (power_inj ok k),ih]
  simp [Int.add_mul]

theorem solo (a : Motion) : power a 1 = a := by
  rw [power,baseLeft]

theorem via_step (a : Motion) (k : Nat) (q : Digit) :
    (power a k).dest (a.dest q) = (power a (k+1)).dest q := by
  have h := congrArg (fun b : Motion => b.dest q) (power_add a 1 k)
  rw [solo,Nat.add_comm] at h
  exact h.symm

theorem uniform_sum (d : Bool → Int) (t : Bool) : (uniform d).fee.sum t = 5 * d t := by
  simp [uniform,Fee.sum]
  omega

end Pinwheel.Collective.Arithmetic
