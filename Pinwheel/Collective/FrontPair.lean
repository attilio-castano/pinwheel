import Pinwheel.Collective.FrontPanel

/-! A shortest two-block cycle on six labels and five decisions per date. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

def sixA := place 9 6 [8,9,10,11,12,13]
def sixB := place 9 6 [11,13,14,15,17,18]
def sixC := place 9 6 [17,18,19,20,21,22]

abbrev Placed := Placement 9 6
def Block (P Q : Map) (n : Nat) := Universal 9 6 5 P Q (even 9) n

variable {P Q R : Map}

theorem sixA.valid : Placed sixA := by
  unfold Placed sixA
  apply place.valid (by decide)
  decide +kernel

theorem sixB.valid : Placed sixB := by
  unfold Placed sixB
  apply place.valid (by decide)
  decide +kernel

theorem sixC.valid : Placed sixC := by
  unfold Placed sixC
  apply place.valid (by decide)
  decide +kernel

theorem ten : Block sixA sixB 10 := by
  exact certificate (u := 5) (B := 5) (by decide) sixA.valid sixB.valid
    [14,12,8,17,2,4,8,17,2,4] (by decide +kernel)

theorem eleven : Block sixB sixC 11 := by
  exact certificate (u := 5) (B := 5) (by decide) sixB.valid sixC.valid
    [8,17,2,4,8,17,2,4,8,25,27] (by decide +kernel)

theorem returns : sixC = plus sixA 9 := by
  funext i
  obtain ⟨a,lo,hi⟩ := window (by decide : (0 : Int) < 6) 0 i
  have checkAll : check 6 (fun x => decide (sixC x = plus sixA 9 x)) := by decide +kernel
  have := of_decide_eq_true (check.apply checkAll (i := i-a*6) (by omega) (by omega))
  rw [sixC.valid.turn.retreat,(sixA.valid.plus 9).turn.retreat] at this; omega

theorem nearSeam (s : Placed P) (d : Placed Q) (ok : Block P Q n) (short : n < 11) :
    n = 10 ∧ P 0%9 = 8 ∧ Q 0%9 ≠ 8 := by
  have cal : Waits 9 5 (even 9) := even.calendar (by decide : (0 : Int) < 9)
  have lower := pressure s d cal ok (by decide) (i := 0) (by decide) (by decide)
    (a := 1) (by decide) (by decide)
  have full : 1*5+1 < even 9 (P 0+(Q 5-P 0)+1)-even 9 (P 0) := by
    rw [show P 0+(Q 5-P 0) = Q 5 by omega]; exact lower
  have upper : Q 5 ≤ P 0+n := ((universal_iff s d cal (B := 5) (by decide)).mp ok).2.top
    0 (by decide) (by decide)
  have := rare (m := 5) (k := 9) (d := 1) (r := 1) (by decide) (by decide) (by decide)
    (by decide) full (by omega)
  have := d.gap (by decide : (0 : Int) ≤ 5)
  have edge := d.step 5
  rw [show (5 : Int)+1 = 0+6 by decide,d.turn] at edge; omega

theorem twoBlocks (left : Placed P) (middle : Placed Q) (right : Placed R)
    (a : Block P Q n) (b : Block Q R t) : 21 ≤ n+t := by
  have := nearSeam left middle a
  have := nearSeam middle right b
  by_cases fst : n < 11 <;> by_cases snd : t < 11 <;> grind

theorem twoOptimal (z : Int) :
    ∃ P Q R, Placed P ∧ Placed Q ∧ Placed R ∧ R = plus P 9 ∧
      P = plus sixA (z*9) ∧ Block P Q 10 ∧ Block Q R 11 := by
  refine ⟨_,_,_,sixA.valid.plus (z*9),sixB.valid.plus (z*9),sixC.valid.plus (z*9),?_,rfl,
    Universal.plus ten z,Universal.plus eleven z⟩
  rw [returns]; funext i; unfold plus; omega

end Pinwheel.Collective.Front
