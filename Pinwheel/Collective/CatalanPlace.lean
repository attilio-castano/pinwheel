import Pinwheel.Collective.CatalanTrack
import Pinwheel.Collective.SynthesisEven

/-! Place all the clamps with the same table for every rule. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

structure Ready (k b : Int) (n : Nat) (w : Map) : Prop where
  positive : 0 < k
  unit : UnitSteps w
  repeats : ∃ m, Period k m w
  room : ∀ q, 0 ≤ q → q < k-1 → Good k w b n q

variable (a : Ready k b n w)

def rank (b : Int) (w : Map) (i j : Int) := w (b+i-j)+j

private theorem findWait (u : UnitSteps w) (lo : w i ≤ z) (hi : z < w j) :
    ∃ x, i ≤ x ∧ x < j ∧ w x = z ∧ w (x+1) = w x+1 := by
  have le : i ≤ j := by
    apply Int.le_of_not_gt
    intro lt
    have := u.sorted j i (by omega)
    omega
  revert hi
  refine interval (P := fun y => z < w y → ∃ x, i ≤ x ∧ x < y ∧ w x = z ∧ w (x+1) = w x+1)
    (by intro; omega) ?_ le
  intro y left ih right
  by_cases earlier : z < w y
  · obtain ⟨x,p,q,e,h⟩ := ih earlier; exact ⟨x,p,by omega,e,h⟩
  have := u y
  exact ⟨y,left,by omega,by omega,by omega⟩

private theorem Ready.existsSpot (a : Ready k b n w) (c : Cell k i j) :
    ∃ x, b+i ≤ x ∧ x ≤ b+n+j ∧ w x = rank b w i j ∧ w (x+1) = w x+1 := by
  obtain ⟨lo,lt,hi⟩ := c
  have room := a.room j lo (by omega)
  unfold Good at room
  have := a.unit.sorted (b+i-j) (b+k-1-j) (by omega)
  unfold rank
  obtain ⟨x,left,right,e,h⟩ := findWait a.unit (show w (b+i-j) ≤ w (b+i-j)+j by omega)
    (show w (b+i-j)+j < w (b+n+j+1) by omega)
  have := a.unit.bound left
  exact ⟨x,by omega,by omega,e,h⟩

open Classical in
noncomputable def Ready.spot (i j : Int) :=
  if c : Cell k i j then Classical.choose (a.existsSpot c) else b

theorem Ready.spec (c : Cell k i j) :
    b+i ≤ a.spot i j ∧ a.spot i j ≤ b+n+j ∧
      w (a.spot i j) = rank b w i j ∧ w (a.spot i j+1) = w (a.spot i j)+1 := by
  unfold spot
  rw [dif_pos c]
  exact Classical.choose_spec (a.existsSpot c)

theorem rank.gap (u : UnitSteps w) (b : Int) (i j r s : Int) :
    min (r-i) (s-j) ≤ rank b w r s-rank b w i j := by
  unfold rank
  rcases Int.le_total (b+i-j) (b+r-s) with le | ge
  · have := u.sorted _ _ le; omega
  have := u.bound ge
  omega

theorem Ready.ordered (c : Cell k i j) (h : Cell k r s) (left : i < r) (right : j < s) :
    a.spot i j < a.spot r s := by
  apply Int.lt_of_not_ge
  intro wrong
  have := a.unit.sorted _ _ wrong
  have := (a.spec c).2.2.1
  have := (a.spec h).2.2.1
  have := rank.gap a.unit b i j r s
  omega

noncomputable def Ready.frame : Frame k b n w where
  positive := a.positive
  repeats := a.repeats
  spot := a.spot
  fits := fun _ _ c => ⟨(a.spec c).1,(a.spec c).2.1⟩
  allowed := fun _ _ c => (a.spec c).2.2.2
  order := fun _ _ _ _ => a.ordered

/-- No restriction on how the program depends on the rule.
The only interface condition is the common start and output alignment. -/
def FrameComplete (k b : Int) (n : Nat) (w : Map) :=
  ∀ f, Rule k f → ∃ ds, ds.length = n ∧ (∀ d ∈ ds, Date k w d) ∧
    ∀ i, 0 ≤ i → i < k → run ds (b+i) = b+n+f i

theorem Ready.complete (a : Ready k b n w) : FrameComplete k b n w := by
  intro h rule
  exact ⟨a.frame.word h,by simp [Frame.word],a.frame.valid _,fun _ => a.frame.run rule⟩

theorem rampRule (lo : 0 ≤ s) : Rule k (fun x => max 0 (x-s)) := by
  constructor <;> intros <;> omega

theorem FrameComplete.ramp (pos : 0 < k) (all : FrameComplete k b n w) (lo : 0 ≤ s) :
    Realizes k w (ramp k b n s) n := by
  obtain ⟨ds,len,valid,runAll⟩ := all _ (rampRule lo)
  refine ⟨ds,len,valid,?_⟩
  funext j
  obtain ⟨v,low,high⟩ := window pos b j
  let i := j-v*k-b
  have small : 0 ≤ i := by unfold i; omega
  have big : i < k := by unfold i; omega
  have ini := runAll i small big
  have val : Synthesis.ramp k b n s (b+i) = b+n+max 0 (i-s) := by
    unfold Synthesis.ramp
    rw [show b+i-b = i by omega,Int.emod_eq_of_lt small big]
    omega
  rw [show j = b+i+v*k by unfold i; omega,(run.period valid).translate,
    (ramp.lift pos b n s).turn.translate,val,ini]

theorem criterion {m : Int} (p : Waits k m w) : FrameComplete k b n w ↔ Ready k b n w := by
  refine ⟨?_,Ready.complete⟩
  intro all
  refine ⟨p.positive,p.unit,⟨_,p.waits⟩,?_⟩
  intro q lo hi
  unfold Good
  apply Int.lt_of_not_ge
  intro bad
  let i := b+k-1-q
  have no := ramp.obstruction (n := n) (i := i) (d := n) p lo hi (by
    rw [show i+↑n-k+2+2*q = b+n+q+1 by unfold i; omega]; exact bad)
  rw [show i-(k-1-q) = b by unfold i; omega] at no
  exact no (all.ramp p.positive (by omega))

end Pinwheel.Collective.Catalan
