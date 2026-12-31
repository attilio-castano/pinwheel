import Pinwheel.Collective.TallyTriangle

/-! An extra combinatorial inequality for unions removes the full-span exception. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def Dom (x : Four) := x.z = 0 ∧ x.a ≤ x.h ∧ x.b ≤ x.h

def Merge (n : Int) (x y : Four) :=
  x.h ≤ x.b+y.a+min x.a (2*(n-y.b)) ∧ x.h ≤ x.a+y.b+min x.b (2*(n-y.a))

structure Even (n : Int) (x y : Four) : Prop where
  region : Region n x (reflect n y)
  left : Dom x
  right : Dom y
  strict : x.h < n
  merge : Merge n x y

theorem Even.thin (r : Even n x y) (q : Full n x (reflect n y))
    (bad : ¬ Far (n-1) (x.a-x.b) ((reflect n y).a-(reflect n y).b)) :
    x.h ≤ 1 := by
  obtain ⟨u,l,v,s,m⟩ := r
  simp only [Region,Point,Dom,Merge,Far,small,reflect] at u l v m bad
  apply Classical.byContradiction
  intro no
  apply q.axis (by omega : 2 ≤ x.h)
  have pair : (x.h = x.b ∧ x.a = 0) ∨ (x.h = x.a ∧ x.b = 0) := by omega
  rcases pair with ⟨p,t⟩|⟨p,t⟩ <;> simp [Common,l.1,← p,t]

theorem boxCross (u : InBox (n-1) a) (v : InBox n b)
    (w : InBox (n-1) c) (z : InBox n d) : small (n*n-n) (a*d-c*b) := by
  have ad := Int.mul_nonneg u.1 z.1
  have cb := Int.mul_nonneg w.1 v.1
  have top := Int.mul_le_mul u.2 z.2 z.1 (by have := u.2; have := u.1; omega)
  have end' := Int.mul_le_mul w.2 v.2 v.1 (by have := w.2; have := w.1; omega)
  rw [Int.sub_mul,Int.one_mul] at top end'
  unfold small
  omega

theorem Even.same (r : Even n x y) :
    small (n*n-n) (det x (reflect n y)) ∧
    small (n*n-n) (det (inside x) (inside (reflect n y))) := by
  obtain ⟨u,l,v,s,_⟩ := r
  simp only [Region,Point,Dom,reflect] at u l v
  constructor
  · have eq : det x (reflect n y) = -((x.h-x.b)*(y.a-y.z)-(x.a-x.z)*(y.h-y.b)) := by
      dsimp [det,reflect]
      grind
    rw [eq,smallNeg]
    apply boxCross <;> unfold InBox <;> omega
  have eq : det (inside x) (inside (reflect n y)) =
      -((x.h-x.a)*(y.b-y.z)-(x.b-x.z)*(y.h-y.a)) := by
    dsimp [det,inside,reflect]
    grind
  rw [eq,smallNeg]
  apply boxCross <;> unfold InBox <;> omega

theorem Even.opposite (r : Even n x y) (q : Full n x (reflect n y)) (size : 3 ≤ n) :
    small (n*n-n) (det (outside x) (outside (reflect n y))) := by
  by_cases f : Far (n-1) (x.a-x.b) ((reflect n y).a-(reflect n y).b)
  · exact relax (Int.le_refl _) (f.bound q.region.1 q.region.2.2.2)
  have narrow' := r.thin q f
  obtain ⟨u,l,v,s,_⟩ := r
  simp only [Region,Point,Dom,reflect] at u l v
  have ab : mag ((x.a-x.b)*((n-y.h)-(n-y.z))) ≤ 1*n := by
    apply prodBound <;> unfold mag <;> omega
  have hz : mag ((x.h-x.z)*((n-y.a)-(n-y.b))) ≤ 1*n := by
    apply prodBound <;> unfold mag <;> omega
  have size' := Int.mul_le_mul_of_nonneg_right size (show 0 ≤ n by omega)
  unfold mag at ab hz
  dsimp [small,det,outside,reflect]
  omega

theorem Even.bound (r : Even n x y) (size : 3 ≤ n) (ok : Unique x y g) : g < n*(n-1) := by
  rw [Int.mul_sub,Int.mul_one]
  apply upper (by omega) (Int.le_refl _) r.region _ ((reflected n).mpr ok)
  intro t
  exact t.envelope (by omega) (Int.le_refl _) r.same.1 r.same.2 (r.opposite t size)

end Pinwheel.Collective.Tally
