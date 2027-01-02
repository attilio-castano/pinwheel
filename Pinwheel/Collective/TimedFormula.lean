import Pinwheel.Collective.TimedShortcut

/-! Compilation of positive formulas. The input labels can even
repeat if their owners are willing to send again. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

inductive Formula
  | atom (n : Nat)
  | both (a b : Formula)
  | either (a b : Formula)

namespace Formula

def truth (word : Line) : Formula → Prop
  | .atom n => word n
  | .both x y => x.truth word ∧ y.truth word
  | .either x y => x.truth word ∨ y.truth word

def labels : Formula → List Nat
  | .atom n => [n]
  | .both x y | .either x y => x.labels ++ y.labels

def width : Formula → Nat
  | .atom _ => 0
  | .both x y => x.width + y.width + 1
  | .either x y => x.width + y.width

def depth : Formula → Nat
  | .atom _ => 0
  | .both x y => x.depth + y.depth
  | .either x y => x.depth + y.depth + (if x.width = 0 ∨ y.width = 0 then 0 else 1)

def emit : Formula → Nat → Nat → Nat → Plan
  | .atom n, lo, _, hi => .one [⟨n,lo,hi⟩]
  | .both x y, lo, base, hi =>
    let cut := base+x.width+1
    (x.emit lo base cut).splice (y.emit cut cut hi)
  | .either x y, lo, base, hi =>
    (x.emit lo base hi).choice (y.emit lo (base+x.width) hi) x.width y.width

variable {F : Formula}

theorem cost (F : Formula) (lo base hi : Nat) :
    (F.emit lo base hi).depth = F.depth ∧
    (F.emit lo base hi).sends.map Veto.owner = F.labels := by
  induction F generalizing lo base hi
  · exact ⟨rfl,rfl⟩
  · rename_i x y ix iy
    let cut := base+x.width+1
    obtain ⟨dx,sx⟩ := ix lo base cut
    obtain ⟨dy,sy⟩ := iy cut cut hi
    obtain ⟨u,v⟩ := Plan.splice_cost (x.emit lo base cut) (y.emit cut cut hi)
    simp only [emit,depth,labels,← show cut = base+x.width+1 from rfl,u,v,List.map_append,dx,dy,sx,sy]
    simp
  rename_i x y ix iy
  obtain ⟨dx,sx⟩ := ix lo base hi
  obtain ⟨dy,sy⟩ := iy lo (base+x.width) hi
  obtain ⟨u,v⟩ := Plan.choice_cost (x.emit lo base hi) (y.emit lo (base+x.width) hi)
    x.width y.width
  simp only [emit,depth,labels,u,v,List.map_append,dx,dy,sx,sy]
  simp

theorem correct (F : Formula) (word : Line) (l : lo ≤ base) (r : base+F.width < hi) :
    Correct (F.emit lo base hi) word lo base F.width hi (F.truth word) := by
  induction F generalizing lo base hi
  · exact single _ _ l r
  · rename_i x y ix iy
    rw [width] at r
    let cut := base+x.width+1
    have left := ix (hi := cut) l (by unfold cut; omega)
    have right := iy (base := cut) (Nat.le_refl _) (hi := hi) (by unfold cut; omega)
    exact left.both right rfl
  rename_i x y ix iy
  rw [width] at r
  exact (ix (hi := hi) l (by omega)).either
    (iy (base := base+x.width) (by omega) (by omega))

end Formula

end Pinwheel.Collective.Timed
