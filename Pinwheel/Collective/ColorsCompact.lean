import Pinwheel.Collective.ColorsWidth
import Pinwheel.Collective.ColorsLaw

/-! A whole price profile has a finite synthesis bound independent
of the number of request items. The absolute price may change. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}

def Bounded (k : Nat) (p : SetOf n → Nat) :=
  ∃ w : Word n, w.length ≤ (k+4)*p full ∧ (∀ x, Returns k (read w x)) ∧
    ∀ x v, laps k 0 (read w x ++ v) = p x + laps k 0 v

variable {p s : SetOf n → Nat}

theorem Bounded.zero (k n : Nat) : Bounded k (fun (_ : SetOf n) => 0) := by
  exact ⟨[],by simp,fun _ => ⟨fun _ h => h,fun _ _ _ _ h => h⟩,by simp [read]⟩

theorem Bounded.block (hk : 3 ≤ k) (b : Block k w) : Bounded k (turns k w) := by
  refine ⟨w++[const false],by simpa using blockLimit hk b,?_,?_⟩
  · intro x
    rw [seq]
    exact b.1 x
  intro x v
  rw [seq]
  exact apart (read w x) v k 0

theorem Bounded.add (left : Bounded k p) (right : Bounded k s) :
    Bounded k (fun x => p x + s x) := by
  obtain ⟨l,ll,lr,lx⟩ := left
  obtain ⟨r,rl,rr,rx⟩ := right
  refine ⟨l++r,?_,?_,?_⟩
  · rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add ll rl
  · intro x
    rw [seq]
    exact (lr x).seq (rr x)
  intro x v
  rw [seq,List.append_assoc,lx,rx,Nat.add_assoc]

theorem compact (hk : 3 ≤ k) (ok : ∀ x, Returns k (read w x)) :
    ∃ t : Word n, t.length ≤ (k+4)*(turns k w full - turns k w empty) ∧
      (∀ x, Returns k (read t x)) ∧
      ∀ x, turns k w x = turns k w empty + turns k t x := by
  obtain ⟨v,cut,zero⟩ := trim hk w
  have active : Safe k v := fun x =>
    ((cut.returns x).mp (ok x)).seq (rotates hk)
  have bound : Bounded k (turns k v) := blocks hk (Bounded.zero _ _)
    (fun _ b _ => Bounded.block hk b) (fun _ _ => Bounded.add) active zero
  obtain ⟨t,len,returns,count⟩ := bound
  refine ⟨t,?_,returns,?_⟩
  · rw [cut.price full,Nat.add_sub_cancel]
    exact len
  intro x
  have h : turns k t x = turns k v x := by
    simpa [turns,laps] using count x []
  rw [h,cut.price x,Nat.add_comm]

end Pinwheel.Collective.Colors
