import Pinwheel.Collective.BlocksCompose

/-! A diagnostic uses one active block per stride, with independent repetitions allowed. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}
variable {x y z : List Bool} {F G : Nat → Nat → Nat}
variable {S : List Bool → Prop} {us vs : List (List Bool)}

def Metered (p : Nat) (S : List Bool → Prop) := ∀ w, S w → w.length = p
def Common (p : Nat) (S : List Bool → Prop) :=
  ∃ j, j < p ∧ ∀ w, S w → w[j]? = some true

def test (p d : Nat) (w : List Bool) := w ++ off (p*(d-1))
def series (p d : Nat) (us : List (List Bool)) := us.flatMap (test p d)

def Pass (p d n : Nat) (S : List Bool → Prop) :=
  ∀ us, us.length ≤ n → (∀ w ∈ us, S w) → hits (p*d) 0 (series p d us) = us.length

theorem testLength (len : w.length = p) (pos : 0 < d) : (test p d w).length = p*d := by
  rw [test,List.length_append,len,off,List.length_replicate,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right p pos
  omega

theorem First.tested (len : w.length = p) (pos : 0 < d) (h : First w q i) :
    hits (p*d) q (test p d w) = 1 ∧ act (p*d) (test p d w) q = i := by
  have lo := h.inside
  have first : First (test p d w) q i := by
    refine ⟨h.1,?_,?_⟩
    · rw [test,List.getElem?_append,if_pos lo,h.2.1]
    intro t le lt
    rw [test,List.getElem?_append,if_pos (by omega)]
    exact h.2.2 t le lt
  have length := testLength len pos
  have paid := first.pay (Nat.le_of_eq length)
  omega

theorem Common.count (all : Common p S) (size : Metered p S) (pos : 0 < d) (n : Nat) :
    Pass p d n S := by
  obtain ⟨j,hi,ok⟩ := all
  intro us limit each
  clear limit
  suffices ∀ q, q ≤ j → hits (p*d) q (series p d us) = us.length from this 0 (by omega)
  induction us
  · simp [series,hits]
  rename_i w us ih
  intro q lo
  have a := each w (by simp)
  obtain ⟨i,le,match'⟩ := earliest (ok w a) lo
  obtain ⟨pay,turn⟩ := match'.tested (size w a) pos
  rw [show series p d (w::us) = test p d w ++ series p d us from rfl,hits_append,pay,turn,
    ih (fun v mem => each v (by simp [mem])) i le,List.length_cons,Nat.add_comm]

end Pinwheel.Collective.Blocks
