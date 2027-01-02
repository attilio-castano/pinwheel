import Pinwheel.Collective.TallyPrimitive

/-! Change the vertex or axis under inspection without changing primitivity. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def third (n : Int) (x y : Four) : Four :=
  ⟨n-x.h-y.h,n-x.b-y.b,n-x.a-y.a,n-x.z-y.z⟩
def front (x : Four) : Four := ⟨x.b,x.h,x.a,x.z⟩
def back (x : Four) : Four := ⟨x.h,x.b,x.z,x.a⟩
def inside (x : Four) : Four := ⟨x.h,x.a,x.b,x.z⟩
def outside (x : Four) : Four := ⟨x.a,x.b,x.h,x.z⟩

private theorem Full.turn (r : Full n x y) (f : Four → Four)
    (perm : ∀ (p : Int) (v : Four), Common p (f v) → Common p v) (reg : Region n u v)
    (eq : minor u v = -f (minor x y)) : Full n u v := by
  refine ⟨reg,?_⟩
  intro p pos bad
  apply r.primitive p pos
  apply perm
  rw [eq] at bad
  let z := f (minor x y)
  change Common p ⟨-z.h,-z.b,-z.a,-z.z⟩ at bad
  simpa only [Common,Int.dvd_neg] using bad

theorem Full.third (r : Full n x y) : Full n x (Tally.third n x y) := by
  refine r.turn id (fun _ _ h => h) ?_ ?_
  · have := r.region
    simp only [Region,Point,Tally.third] at this ⊢
    omega
  apply Four.ext <;> change _ = -(_ : Int) <;> dsimp [Tally.third,minor,area] <;> grind

theorem Full.front (r : Full n x y) : Full n (Tally.front x) (Tally.front y) := by
  refine r.turn Tally.front ?_ ?_ ?_
  · rintro p w ⟨b,h,a,z⟩
    exact ⟨h,b,a,z⟩
  · have := r.region
    simp only [Region,Point,Tally.front] at this ⊢
    omega
  apply Four.ext <;> change _ = -(_ : Int) <;> dsimp [Tally.front,minor,area] <;> grind

theorem Full.back (r : Full n x y) : Full n (Tally.back x) (Tally.back y) := by
  refine r.turn Tally.back ?_ ?_ ?_
  · rintro p w ⟨h,b,z,a⟩
    exact ⟨h,b,a,z⟩
  · have := r.region
    simp only [Region,Point,Tally.back] at this ⊢
    omega
  apply Four.ext <;> change _ = -(_ : Int) <;> dsimp [Tally.back,minor,area] <;> grind

theorem Full.inside (r : Full n x y) : Full n (Tally.inside x) (Tally.inside y) := by
  refine r.turn Tally.inside ?_ ?_ ?_
  · rintro p w ⟨h,a,b,z⟩
    exact ⟨h,b,a,z⟩
  · have := r.region
    simp only [Region,Point,Tally.inside] at this ⊢
    omega
  apply Four.ext <;> change _ = -(_ : Int) <;> dsimp [Tally.inside,minor,area] <;> grind

theorem Full.outside (r : Full n x y) : Full n (Tally.outside x) (Tally.outside y) := by
  refine r.turn Tally.outside ?_ ?_ ?_
  · rintro p w ⟨a,b,h,z⟩
    exact ⟨h,b,a,z⟩
  · have := r.region
    simp only [Region,Point,Tally.outside] at this ⊢
    omega
  apply Four.ext <;> change _ = -(_ : Int) <;> dsimp [Tally.outside,minor,area] <;> grind

theorem smallNeg : small k (-a) ↔ small k a := by
  unfold small
  omega

theorem detSwap (x y : Four) : det y x = -det x y := by
  dsimp [det]
  grind

theorem detThird (x y : Four) (n : Int) : det x (third n x y) = -det x y := by
  dsimp [det,third]
  grind

theorem detFront (x y : Four) : det (front x) (front y) = -det x y := by
  dsimp [det,front]
  grind

theorem detBack (x y : Four) : det (back x) (back y) = -det x y := by
  dsimp [det,back]
  grind

end Pinwheel.Collective.Tally
