import Pinwheel.Collective.HistogramArea

/-! The signed cofactor vector is an indistinguishable histogram
difference. A small bound suffices, even without reducing its content. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}

def minor (x y : Four) : Four :=
  ⟨area x.b x.a x.z y.b y.a y.z,area x.a x.h x.z y.a y.h y.z,
    area x.h x.b x.z y.h y.b y.z,area x.a x.b x.h y.a y.b y.h⟩

theorem relation (x y : Four) : Kernel x y (minor x y) := by
  dsimp [Kernel,minor,area,dot,total]
  constructor
  · grind
  constructor <;> grind

theorem sumHB (x y : Four) :
    (minor x y).h + (minor x y).b =
    (x.b-x.h)*(y.a-y.z) - (x.a-x.z)*(y.b-y.h) := by
  dsimp [minor,area]
  grind

theorem sumHA (x y : Four) :
    (minor x y).h + (minor x y).a =
    (x.h-x.a)*(y.b-y.z) - (x.b-x.z)*(y.h-y.a) := by
  dsimp [minor,area]
  grind

theorem sumBA (x y : Four) :
    (minor x y).b + (minor x y).a =
    (x.a-x.b)*(y.h-y.z) - (x.h-x.z)*(y.a-y.b) := by
  dsimp [minor,area]
  grind

theorem minor_mass (p : Fine k x) (q : Fine k y) : mass (minor x y) ≤ limit k := by
  apply smallMass (relation x y).1
  · exact triangle p.1.2.1 p.1.2.2.1 p.1.2.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2
  · exact triangle p.1.2.2.1 p.1.1 p.1.2.2.2 q.1.2.2.1 q.1.1 q.1.2.2.2
  · exact triangle p.1.1 p.1.2.1 p.1.2.2.2 q.1.1 q.1.2.1 q.1.2.2.2
  · exact triangle p.1.2.2.1 p.1.2.1 p.1.1 q.1.2.2.1 q.1.2.1 q.1.1
  · rw [sumHB]
    exact diagonal (straight p) (straight q)
  · rw [sumHA]
    exact diagonal (crossed p) (crossed q)
  · rw [sumBA]
    exact diagonal (last p) (last q)

def unit : Four := ⟨1,0,0,0⟩

theorem fineUnit (size : 3 ≤ k) : Fine k unit := by
  unfold Fine Box Inner Inside InBox unit
  dsimp
  omega

theorem left (x y : Four) : dot y (minor x unit) = -(minor x y).h := by
  dsimp [minor,unit,dot,area]
  grind

theorem right (x y : Four) : dot x (minor unit y) = -(minor x y).h := by
  dsimp [minor,unit,dot,area]
  grind

theorem collision (size : 3 ≤ k) (p : Fine k x) (q : Fine k y) (le : limit k ≤ g) :
    ¬ Sharp x y g := by
  intro ok
  have zeroM := ok _ (relation x y) (Int.le_trans (minor_mass p q) le)
  have h0 := (zero.mp zeroM).1
  have a := relation x unit
  have b := relation unit y
  have empty := fineUnit size
  have x0 := ok (minor x unit) ⟨a.1,a.2.1,by rw [left,h0,Int.neg_zero]⟩
    (Int.le_trans (minor_mass p empty) le)
  have y0 := ok (minor unit y) ⟨b.1,by rw [right,h0,Int.neg_zero],b.2.2⟩
    (Int.le_trans (minor_mass empty q) le)
  have sameX := (zero.mp x0).2.2.2
  have sameY := (zero.mp y0).2.2.2
  simp [minor,area,unit] at sameX sameY
  have limitLarge : 1 ≤ limit k := by
    have one := Int.mul_le_mul size size (by decide) (by omega)
    have two : 0 ≤ (k-1)*(k-1) := Int.mul_nonneg (by omega) (by omega)
    unfold limit
    omega
  have pair : Kernel x y ⟨0,1,-1,0⟩ := by
    simp [Kernel,dot,total]
    omega
  have eq := ok _ pair (show 1 ≤ g by omega)
  contradiction

theorem bound (size : 3 ≤ k) (p : Box k x) (q : Box k y) (ok : Unique x y g) :
    g < limit k := by
  obtain ⟨a,ha,first⟩ := normalize size p
  obtain ⟨b,hb,second⟩ := normalize size q
  have diff : ¬ limit k ≤ g := fun le => collision size ha hb le (ok.sharp.transport first second)
  omega

end Pinwheel.Collective.Histogram
