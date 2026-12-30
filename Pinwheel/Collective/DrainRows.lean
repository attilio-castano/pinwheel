import Pinwheel.Collective.DrainCurve

/-! All 36 states of the four-tick model. Each row gives the time
to enter phase zero with both guards live, the cost of that entry,
and the corrections when a guard finishes earlier. -/
namespace Pinwheel.Collective.Feedback.Drain

abbrev Row := Fin 36

def curve (i : Row) : Curve :=
  let rows : Vector Curve 36 := #v[
    ⟨0,1,1,1,10,0,0,0,0,0⟩,
    ⟨2,5,6,7,6,2,2,30,4,3⟩,
    ⟨2,1,2,3,2,2,2,26,4,3⟩,
    ⟨0,0,0,0,4,1,1,5,1,1⟩,
    ⟨0,5,5,5,3,1,0,4,0,1⟩,
    ⟨0,3,3,3,7,1,1,8,1,1⟩,
    ⟨1,3,5,5,9,1,1,22,3,2⟩,
    ⟨0,2,2,2,0,1,0,1,0,1⟩,
    ⟨0,5,5,5,3,1,0,4,0,1⟩,
    ⟨0,7,7,7,5,1,0,18,2,2⟩,
    ⟨0,4,4,4,8,1,1,9,1,1⟩,
    ⟨1,5,6,6,10,1,1,23,3,2⟩,
    ⟨0,3,3,3,1,1,0,14,2,2⟩,
    ⟨0,0,0,0,4,1,1,5,1,1⟩,
    ⟨1,1,2,2,6,1,1,19,3,2⟩,
    ⟨0,5,5,5,9,1,1,10,1,1⟩,
    ⟨0,2,2,2,0,1,0,1,0,1⟩,
    ⟨0,1,1,1,5,1,1,6,1,1⟩,
    ⟨0,4,4,4,2,1,0,15,2,2⟩,
    ⟨0,5,5,5,3,1,0,4,0,1⟩,
    ⟨0,1,1,1,5,1,1,6,1,1⟩,
    ⟨0,3,3,3,1,1,0,2,0,1⟩,
    ⟨0,0,0,0,9,0,0,11,2,1⟩,
    ⟨0,0,0,0,10,1,2,23,4,2⟩,
    ⟨0,3,3,3,1,1,0,2,0,1⟩,
    ⟨0,5,5,5,3,1,0,4,0,1⟩,
    ⟨0,5,5,5,9,1,1,10,1,1⟩,
    ⟨1,5,6,6,10,1,1,23,3,2⟩,
    ⟨0,2,2,2,6,1,1,7,1,1⟩,
    ⟨0,7,7,7,5,1,0,18,2,2⟩,
    ⟨0,2,2,2,6,1,1,19,3,2⟩,
    ⟨0,4,4,4,2,1,0,3,0,1⟩,
    ⟨0,5,5,5,3,1,0,4,0,1⟩,
    ⟨0,4,4,4,2,1,0,15,2,2⟩,
    ⟨0,0,0,0,9,0,0,11,2,1⟩,
    ⟨0,0,0,0,10,1,2,23,4,2⟩]
  rows[i.val]

def time (i : Row) (l r : Nat) := ((curve i).dc l r, (curve i).de l r)
def key (i : Row) := (curve i).phaseKey
def Correct := ∀ i : Row, (curve i).Valid (Index.entry i.val)

theorem predicts (all : Correct) (i : Row) {l r : Nat} (lo : 1 ≤ l) (hi : 1 ≤ r) :
    both ⟨Index.entry i.val,l,r⟩ (time i l r).1 (time i l r).2 :=
  (curve i).timing _ _ _ (all i) lo hi

end Pinwheel.Collective.Feedback.Drain
