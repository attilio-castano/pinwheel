import Pinwheel.Collective.ChargeCode
import Pinwheel.Collective.Transform

/-! Six pairs of ordinary words. Drive the lower word on at least
one port to take that branch. The second action requires every owner
to choose high. Both branches receive the same initial state. -/
namespace Pinwheel.Collective.Feedback.Choice

open Rate Weight Index Transform Fee

structure Words where
  n : Nat
  l : Nat
  h : Nat

def plus : Words := ⟨95, 0x62362222223622222237f037, 0x72362236223622362237f037⟩
def minus : Words := ⟨82, 0x1b80223788888888ddbb7, 0x1ba622378888d888ddbb7⟩
def lose : Words := ⟨51, 0x262222223711f, 0x662236223711f⟩
def swap : Words := ⟨59, 0x447e23622222237, 0x447f23622362237⟩
def left : Words := ⟨20, 0x88df, 0xfffff⟩
def right : Words := ⟨32, 0x180ff, 0x8e987ff⟩

def bump (i j : Digit) := basis false i + (basis true i - basis true j)
def swapFee := basis false 0 - basis false 1 + (basis true 1 - basis true 4)

namespace Words

def low (w : Words) := digits w.n w.l
def high (w : Words) := digits w.n w.h
def difference (w : Words) := ofWord w.high - ofWord w.low

def Acts (w : Words) (f g : Op) :=
  w.h &&& w.l = w.l ∧ ∀ i : Digit,
    arrive w.low i.val = (f i).val ∧ arrive w.high i.val = (g i).val

def Spends (w : Words) (d : Fee) :=
  ∀ s (i : Digit), (bill s i.val w.high : Int) - bill s i.val w.low = d s i

variable {w : Words} {f g : Op} {d : Fee}

theorem below (ok : w.Acts f g) : Below w.low w.high := by
  refine ⟨by simp [low,high], ?_⟩
  rw [low,high, shared, ok.1]

theorem write (ok : w.Acts f g) : Offers f g 0 w.difference := by
  have all : Offers f g (ofWord w.low) (ofWord w.high) := by
    refine ⟨w.low, w.high, _, below ok, Pays.measured ?_, Pays.measured ?_⟩
    · intro q
      have lt : q.val < 36 := by omega
      rw [← represented q, ← (advance _ lt).2, (ok.2 q).1, represented]
    intro q
    have lt : q.val < 36 := by omega
    rw [← represented q, ← (advance _ lt).2, (ok.2 q).2, represented]
  apply (Palette.common (-(ofWord w.low))).annotate all
  · intro s q
    simp
    omega
  intro s q
  simp [difference]
  omega

theorem make (ok : w.Acts f g) (price : w.Spends d) : Offers f g 0 d := by
  have eq : w.difference = d := by
    ext s i
    have lt : i.val < 36 := by omega
    simp only [difference, Fee.sub_at, ofWord_at]
    rw [← represented, ← counted lt, ← counted lt]
    exact price s i
  rw [← eq]
  exact write ok

end Words

theorem verified :
    (plus.Acts id id ∧ plus.Spends (bump 0 1)) ∧
    (minus.Acts id id ∧ minus.Spends (-(bump 0 1))) ∧
    (lose.Acts id id ∧ lose.Spends (-(basis true 0))) ∧
    (swap.Acts id (exchange 0 1) ∧ swap.Spends swapFee) ∧
    left.Acts (collapse 0 1) id ∧ right.Acts id (collapse 0 1) := by
  unfold Words.Acts Words.Spends
  decide +kernel

end Pinwheel.Collective.Feedback.Choice
