import Pinwheel.Collective.FrontCarry

/-! The least separated reference can be updated without the whole history. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P Q : Map} (src : Placement k h P)

theorem Placement.lower (u : UnitSteps w) (t) (le : i ≤ j) :
    advance w (src.peak w t i)+(j-i) ≤ src.peak w (t+1) j := by
  have := src.move u t i
  have := src.room u (t+1) le
  unfold advance
  split
  · rename_i eq; have := src.force eq; omega
  omega

private theorem Placement.source (u : UnitSteps w) (b : Pairs P w (t+1) j z) :
    ∃ i, i ≤ j ∧ z ≤ advance w (src.peak w t i)+(j-i) := by
  obtain ⟨a,le,hi,stop⟩ := b
  by_cases early : z ≤ P a
  · have := src.bounds w t j; have := advance.range w (src.peak w t j)
    have := src.gap le; exact ⟨j,by omega,by omega⟩
  suffices ∀ j, a ≤ j → z ≤ P a+(j-a)+(↑t+1) → w z-w (P a) ≤ j-a →
      ∃ i, i ≤ j ∧ z ≤ advance w (src.peak w t i)+(j-i) from this j le (by omega) stop
  refine interval (i := P a) (P := fun x => ∀ j, a ≤ j → x ≤ P a+(j-a)+(↑t+1) →
    w x-w (P a) ≤ j-a → ∃ i, i ≤ j ∧ x ≤ advance w (src.peak w t i)+(j-i)) ?_ ?_ (by omega)
  · intro y left _ _
    have := src.bounds w t y; have := src.gap left
    have := advance.range w (src.peak w t y); exact ⟨y,by omega,by omega⟩
  intro x lo ih y hy dist count
  by_cases free : w (x+1) = w x
  · have b : x ≤ src.peak w t y := src.maximal ⟨a,hy,by omega,by omega⟩
    have := advance.sorted w _ _ b
    rw [show advance w x = x+1 by simp [advance,free]] at this
    exact ⟨y,by omega,by omega⟩
  have := u.sorted _ _ lo
  have := u x
  obtain ⟨i,small,bound⟩ := ih (y-1) (by omega) (by omega) (by omega)
  exact ⟨i,by omega,by omega⟩

theorem Placement.witness (cal : Waits k m w) (t j) : ∃ i, i ≤ j ∧ j < i+h ∧
    src.peak w (t+1) j = advance w (src.peak w t i)+(j-i) := by
  obtain ⟨i,le,hi⟩ := src.source cal.unit (src.hit w (t+1) j)
  generalize e : (j-i).toNat = b
  induction b using Nat.strongRecOn generalizing i
  rename_i b ih
  by_cases doneHere : j < i+h
  · exact ⟨i,le,doneHere,Int.le_antisymm hi (src.lower cal.unit t le)⟩
  have := src.labels
  apply ih ((j-(i+h)).toNat) (by omega) (i+h) (by omega) _ rfl
  rw [src.period cal.waits,advance.period cal.waits]
  have := src.size; omega

theorem Placement.zero (w j) : src.peak w 0 j = P j := by
  have := src.bounds w 0 j; omega

theorem Placement.intermediate (cal : Waits k m w) (t) :
    Placement k h (src.peak w t) := by
  refine ⟨src.labels,?_,src.period cal.waits t⟩
  intro i; have := src.room cal.unit t (show i ≤ i+1 by omega); omega

theorem Placement.restart (cal : Waits k m w) (n t) :
    (src.intermediate cal n).peak w t = src.peak w (n+t) := by
  induction t
  · funext j; rw [Placement.zero,Nat.add_zero]
  rename_i t ih
  funext j
  rw [← Nat.add_assoc]
  apply Int.le_antisymm
  · obtain ⟨i,le,_,witness⟩ := (src.intermediate cal n).witness cal t j
    rw [witness,ih]; exact src.lower cal.unit _ le
  obtain ⟨i,le,_,witness⟩ := src.witness cal (n+t) j
  rw [witness,← ih]; exact (src.intermediate cal n).lower cal.unit _ le

theorem Placement.slow (ok : ∀ j, src.peak w n j ≤ Q j)
    (le : i ≤ j) (few : w (Q j+1)-w (P i) ≤ j-i) : (n : Int) ≤ Q j-P i-(j-i) := by
  apply Int.le_of_not_gt
  intro far
  have := src.maximal (t := n) (j := j) (z := Q j+1) ⟨i,le,by omega,few⟩
  have := ok j; omega

theorem Placement.push (dst : Placement k h Q) (cal : Waits k m w) (t)
    (a : ∀ i, P i ≤ Q i) (j) : src.peak w t j ≤ dst.peak w t j := by
  obtain ⟨i,le,_,_⟩ := src.hit w t j
  have := a i
  have := cal.unit.sorted _ _ this
  exact dst.maximal ⟨i,le,by omega,by omega⟩

include src

theorem Placement.cone (dst : Placement k h Q) (speed : Speed h B P Q n) (size : 0 ≤ B) (j) :
    Q j ≤ P j+n := by
  obtain ⟨a,lo,hi⟩ := window src.labels 0 j
  have reach := speed.top (j-a*h) (by omega) (by omega)
  have := dst.mono (i := j-a*h) (j := min (h-1) (j-a*h+B)) (by omega)
  rw [src.turn.retreat] at reach
  rw [dst.turn.retreat] at this; omega

theorem criterion (dst : Placement k h Q) (cal : Waits k m w) (size : 0 ≤ B) :
    Universal k h B P Q w n ↔ (∀ j, 0 ≤ j → j < h → src.peak w n j ≤ Q j) ∧ Speed h B P Q n := by
  rw [universal_iff src dst cal size]
  refine ⟨fun ⟨ok,s⟩ => ⟨fun j _ _ => src.ending cal.unit ok j,s⟩,?_⟩
  rintro ⟨stop,speed⟩
  refine ⟨⟨src.cone dst speed size,?_⟩,speed⟩
  exact fun _ _ le few => src.slow (Q := Q) (w := w) (n := n) (by
    intro j
    obtain ⟨a,lo,hi⟩ := window src.labels 0 j
    have good := stop (j-a*h) (by omega) (by omega)
    rw [(src.period cal.waits n).retreat,dst.turn.retreat] at good
    omega) le few

end Pinwheel.Collective.Front
