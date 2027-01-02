import Pinwheel.Collective.ColorsSingles

/-! A single break between two segments lets the rhythm restart.
Both segments go from A to B. No losing offer needs both endpoints. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}
variable {A B C P : Flag n} {α β γ ρ : Bool}
variable {p : Nat}

def double (k p q : Nat) (A B C : Flag n) :=
  bridge ((k+1)*p) A B C ++ bridge ((k+1)*q) A B C

def ends (m : Nat) (α β : Bool) := α::(on (m-1) ++ [β])

theorem leftEnd (hm : 0 < m) (β : Bool) : ends m true β = on m ++ [β] := by
  cases m
  · omega
  simp [ends,on,List.replicate_succ]

theorem rightEnd (hm : 0 < m) (α : Bool) : ends m α true = α::on m := by
  rw [ends,show on (m-1) ++ [true] = on m from
    (joinOn (m-1) 1).symm.trans (congrArg on (by omega))]

theorem chargeEnds (hk : 3 ≤ k) (hp : 0 < (k+1)*p) (hq : 0 < (k+1)*q)
    (yes : (α || β) = true) :
    Charged k (p+q) (ends ((k+1)*p) α β ++ ends ((k+1)*q) α β ++ [false]) := by
  cases α <;> cases β
  · contradiction
  · rw [rightEnd hp,rightEnd hq,List.cons_append]
    have joint := ((whole hk p).endMiss hk).join ((whole hk q).endMiss hk)
    simp only [List.append_assoc,List.singleton_append] at joint
    rw [List.cons_append,List.append_assoc,List.cons_append]
    exact joint.miss hk
  · rw [leftEnd hp,leftEnd hq]
    exact (((whole hk p).endMiss hk).join ((whole hk q).endMiss hk)).endMiss hk
  rw [ends,ends,endsOn,endsOn,← joinOn]
  rw [show (k+1)*p-1+2+((k+1)*q-1+2) = (k+1)*(p+q)+2 by rw [Nat.mul_add]; omega]
  exact twoMore hk _

theorem doubleRule (hk : 3 ≤ k) (hp : 0 < (k+1)*p) (hq : 0 < (k+1)*q)
    (rp : ((k+1)*p)%3 ≠ 1) (rq : ((k+1)*q)%3 ≠ 1) (A B C : Flag n) :
    (double k p q A B C).length = (k+1)*(p+q)+2 ∧
    Delivers k (p+q) (vote A B C) (double k p q A B C) := by
  unfold double
  refine ⟨?_,fun x => ?_⟩
  · rw [List.length_append,bridgeLength,bridgeLength,Nat.mul_add]; omega
  rw [seq]
  unfold vote
  by_cases high : majority (A.val x) (B.val x) (C.val x) = true
  · have either : (A.val x || B.val x) = true := by unfold majority at high; grind
    rw [if_pos high,bridgeHigh hp high,bridgeHigh hq high,endpoint,endpoint,if_neg rp,if_neg rq]
    exact chargeEnds hk hp hq either
  rw [if_neg high,List.append_assoc]
  have low := Bool.eq_false_iff.mpr high
  apply bridgeLow hk hp low
  rw [endpoint,if_neg rp]
  exact bridgeStart hk hq low

end Pinwheel.Collective.Colors
