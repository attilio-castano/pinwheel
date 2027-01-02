import Pinwheel.Collective.TallyEven
import Pinwheel.Collective.TallyUnion

/-! Price any pair of masks by their separate activations and their union. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {n g d : Int} {w : List (Bool × Bool)} {m k : Nat}

abbrev Mask := Bool × Bool

def bill (cost : List Bool → Int) (w : List Mask) : Four :=
  ⟨cost (w.map (join Prod.fst Prod.snd)),cost (w.map Prod.snd),cost (w.map Prod.fst),0⟩

def Good (w : List Mask) (g : Int) := Unique (bill X w + bill Y w) (bill Y w) g

theorem region (width : (w.length : Int) ≤ 2*n) : Region n (bill X w) (reflect n (bill Y w)) := by
  have one (f : Mask → Bool) : Point n (X (w.map f)) (n-Y (w.map f)) := by
    have all := within (w.map f)
    rw [List.length_map] at all
    unfold Point
    omega
  exact ⟨one _,one _,one _,by dsimp [Point,bill,reflect]; omega⟩

theorem narrower (width : (w.length : Int) < 2*n) : Even n (bill X w) (bill Y w) := by
  let both : Mask → Bool := join Prod.fst Prod.snd
  have a := (raise (f := Prod.fst) (g := both) (by simp [both,join] <;> grind) w).1
  have b := (raise (f := Prod.snd) (g := both) (by simp [both,join] <;> grind) w).1
  refine ⟨region (by omega),⟨rfl,a.1,b.1⟩,⟨rfl,a.2,b.2⟩,?_,?_⟩
  · change X (w.map both) < n
    have top := (List.count_le_length (l := w.map both) (a := true))
    rw [List.length_map] at top
    have pair := (within (w.map both)).2.1
    unfold X C at *
    omega
  have p := merge Prod.fst Prod.snd w
  have q := merge Prod.snd Prod.fst w
  have comm : (join Prod.snd Prod.fst : Mask → Bool) = join Prod.fst Prod.snd :=
    funext (fun _ => Bool.or_comm ..)
  rw [comm] at q
  dsimp [Merge,bill]
  omega

theorem Good.long (h : Least n d) (width : (w.length : Int) ≤ 2*n) (ok : Good w g) :
    g < n*n-d := by
  exact h.bound (region width) ((reflected n).mpr (twoBills.mp ok))

theorem Good.short (size : 3 ≤ n) (width : (w.length : Int) < 2*n) (ok : Good w g) :
    g < n*(n-1) := by
  exact (narrower width).bound size (twoBills.mp ok)

end Pinwheel.Collective.Tally
