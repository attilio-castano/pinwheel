import Pinwheel.Collective.DrainBase

/-! Completion times at an arbitrary symbol boundary. The formulas
include the early exit of either guard. Check only the short cases
and the entry into the three periodic regimes. -/
namespace Pinwheel.Collective.Feedback.Drain

structure Curve where
  cut : Nat
  early : Nat
  single : Nat
  later : Nat
  base : Nat
  hold : Nat
  delay : Nat
  join : Nat
  spentC : Nat
  spentE : Nat
  deriving Repr

namespace Curve

variable (p : Curve) (s : Joint) (l r : Nat)

/-- C offsets are stored shifted up by two to keep all arithmetic natural. -/
def offset := if l ≤ p.cut then p.early else if r = 1 then p.single else p.later
def dc := 6*l + p.offset l r - 2
def de := 11*r + p.base + min (r-p.hold) ((l-p.delay)/2)
def phaseKey := p.join % 12

def Small :=
  p.cut ≤ 2 ∧ p.early ≤ p.single ∧ p.single ≤ p.later ∧
  p.later ≤ p.early+2 ∧ p.later ≤ 7 ∧ p.base ≤ 10 ∧ p.hold ≤ 2 ∧ p.delay ≤ 2
deriving Decidable

/-- Enter the common 12-cycle with spare credit on both sides. -/
def Entry :=
  p.spentC ≤ 4 ∧ p.spentE ≤ 3 ∧ p.hold ≤ p.spentE ∧
  p.later+6*p.spentC = p.join+1 ∧
  p.delay+2*p.spentE = p.spentC+2*p.hold ∧
  p.join+10+p.hold = p.base+12*p.spentE ∧
  after ⟨s,5,4⟩ p.join = ⟨phase 0,5-p.spentC,4-p.spentE⟩
deriving Decidable

/-- Only C left to run. Check its last hit and the earlier E completion. -/
def OnlyC :=
  let h : State := ⟨s,9,r⟩
  after h (p.dc 9 r-4) = cOnly 0 ∧
  Right h (p.de 9 r-2) ∧ 0 < (after h (p.de 9 r-2)).left
deriving Decidable

def OnlyE :=
  let h : State := ⟨s,l,6⟩
  after h (p.de l 6-11) = eOnly 0 ∧
  Left h (p.dc l 6-2) ∧ 0 < (after h (p.dc l 6-2)).right
deriving Decidable

def Valid :=
  p.Small ∧ p.Entry s ∧
  (∀ r : Fin 3, p.OnlyC s (r.val+1)) ∧ (∀ l : Fin 4, p.OnlyE s (l.val+1)) ∧
  ∀ i : Fin 8, ∀ j : Fin 5, both ⟨s,i.val+1,j.val+1⟩
    (p.dc (i.val+1) (j.val+1)) (p.de (i.val+1) (j.val+1))
deriving Decidable

theorem bulk (small : p.Small) (ent : p.Entry s) (lo : 5 ≤ l) (hi : 4 ≤ r) :
    both ⟨s,l,r⟩ (p.dc l r) (p.de l r) := by
  obtain ⟨sc,se,h,cost,offsets,cadence,go⟩ := ent
  have more := lift (l-5) (r-4) go ⟨Or.inr (by dsimp; omega),Or.inr (by dsimp; omega)⟩
  let a := l-p.spentC-1
  let b := r-p.spentE-1
  have step : after ⟨s,l,r⟩ p.join = start a b := by
    simpa only [extra,start,Nat.sub_add_cancel lo, Nat.sub_add_cancel hi,
      show l-5+(5-p.spentC) = a+1 by omega, show r-4+(4-p.spentE) = b+1 by omega] using more
  obtain ⟨_,_,cl,er⟩ := zero a b
  have cTime : p.dc l r = p.join+(5+6*a) := by
    unfold dc offset
    unfold Small at small
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  have eTime : p.de l r = p.join+(21+11*b+min (b+1) ((a+1)/2)) := by
    unfold de
    unfold Small at small
    omega
  rw [cTime,eTime]
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_assoc (by omega)]
    exact cl.skip step
  rw [Nat.add_sub_assoc (by omega)]
  exact er.skip step

theorem longC (small : p.Small) (cold : p.OnlyC s r)
    (lo : 9 ≤ l) (hi : 1 ≤ r) (last : r ≤ 3) :
    both ⟨s,l,r⟩ (p.dc l r) (p.de l r) := by
  obtain ⟨solo,er,room⟩ := cold
  have rc := Left.alone (l-9) solo
  have re := Right.more (l-9) er room
  simp only [extra, Nat.sub_add_cancel lo, Nat.zero_add] at rc re
  unfold Small at small
  have constant : p.de l r = p.de 9 r := by unfold de; omega
  have change : p.dc l r-2 = p.dc 9 r-4+(2+6*(l-9)) := by
    unfold dc offset
    simp only [if_neg (show ¬l ≤ p.cut by omega),if_neg (show ¬9 ≤ p.cut by omega)]
    omega
  exact ⟨by unfold dc; omega, by unfold de; omega, by rwa [change], by rwa [constant]⟩

theorem longE (small : p.Small) (cold : p.OnlyE s l)
    (lo : 1 ≤ l) (hi : 6 ≤ r) (last : l ≤ 4) :
    both ⟨s,l,r⟩ (p.dc l r) (p.de l r) := by
  obtain ⟨solo,cl,room⟩ := cold
  have rc := Left.more (r-6) cl room
  have re := Right.alone (r-6) solo
  simp only [extra, Nat.sub_add_cancel hi, Nat.zero_add] at rc re
  unfold Small at small
  have constant : p.dc l r = p.dc l 6 := by simp [dc,offset,show r ≠ 1 by omega]
  have change : p.de l r-2 = p.de l 6-11+(9+11*(r-6)) := by unfold de; omega
  exact ⟨by unfold dc; omega, by unfold de; omega, by rwa [constant], by rwa [change]⟩

theorem timing (ok : p.Valid s) (lo : 1 ≤ l) (hi : 1 ≤ r) :
    both ⟨s,l,r⟩ (p.dc l r) (p.de l r) := by
  obtain ⟨small,ent,cs,es,core⟩ := ok
  by_cases outer : 5 ≤ l ∧ 4 ≤ r
  · exact p.bulk s l r small ent outer.1 outer.2
  by_cases big : 9 ≤ l
  · apply p.longC s l r small _ big hi (by omega)
    simpa only [Nat.sub_add_cancel hi] using cs ⟨r-1,by omega⟩
  by_cases many : 6 ≤ r
  · apply p.longE s l r small _ lo many (by omega)
    simpa only [Nat.sub_add_cancel lo] using es ⟨l-1,by omega⟩
  simpa only [Nat.sub_add_cancel lo,Nat.sub_add_cancel hi] using
    core ⟨l-1,by omega⟩ ⟨r-1,by omega⟩

end Curve

end Pinwheel.Collective.Feedback.Drain
