import Init

/-! Four nonnegative bins have a known total. The positive part
of any nonzero relation gives a collision already at that mass. -/
namespace Pinwheel.Collective.Histogram

structure Four where
  h : Int -- both
  b : Int -- B alone
  a : Int -- A alone
  z : Int -- neither
  deriving DecidableEq, Repr

instance : OfNat Four 0 := ⟨⟨0,0,0,0⟩⟩
instance : Add Four := ⟨fun u v => ⟨u.h+v.h,u.b+v.b,u.a+v.a,u.z+v.z⟩⟩
instance : Sub Four := ⟨fun u v => ⟨u.h-v.h,u.b-v.b,u.a-v.a,u.z-v.z⟩⟩
instance : Neg Four := ⟨fun u => ⟨-u.h,-u.b,-u.a,-u.z⟩⟩

def total (v : Four) := v.h + v.b + v.a + v.z

def dot (x v : Four) := x.h*v.h + x.b*v.b + x.a*v.a + x.z*v.z

def positive (v : Four) : Four := ⟨max v.h 0,max v.b 0,max v.a 0,max v.z 0⟩

def mass (v : Four) := total (positive v)

def valid (v : Four) (g : Int) := total v = g ∧ 0 ≤ v.h ∧ 0 ≤ v.b ∧ 0 ≤ v.a ∧ 0 ≤ v.z

def Kernel (x y v : Four) := total v = 0 ∧ dot x v = 0 ∧ dot y v = 0

def Unique (x y : Four) (g : Int) :=
  ∀ u v, valid u g → valid v g → dot x u = dot x v → dot y u = dot y v → u = v

def Sharp (x y : Four) (g : Int) := ∀ v, Kernel x y v → mass v ≤ g → v = 0

variable {u v w x y : Four} {g i j k n m : Int}

@[ext] theorem Four.ext (h : u.h = v.h) (b : u.b = v.b) (a : u.a = v.a)
    (z : u.z = v.z) : u = v := by
  cases u
  cases v
  simp_all

theorem zero : v = 0 ↔ v.h = 0 ∧ v.b = 0 ∧ v.a = 0 ∧ v.z = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  rintro ⟨h,b,a,z⟩
  exact Four.ext h b a z

theorem equal : u-v = 0 ↔ u = v := by
  rw [zero]
  change u.h-v.h = 0 ∧ u.b-v.b = 0 ∧ u.a-v.a = 0 ∧ u.z-v.z = 0 ↔ _
  exact ⟨fun _ => Four.ext (by omega) (by omega) (by omega) (by omega),by rintro rfl; simp⟩

theorem sub (x u v : Four) : dot x (u-v) = dot x u - dot x v := by
  change x.h*(u.h-v.h) + x.b*(u.b-v.b) + x.a*(u.a-v.a) + x.z*(u.z-v.z) = _
  simp only [dot,Int.mul_sub]
  omega

theorem diff (u v : Four) : total (u-v) = total u - total v := by
  change u.h-v.h + (u.b-v.b) + (u.a-v.a) + (u.z-v.z) = _
  unfold total
  omega

theorem bounded (hu : valid u g) (hv : valid v g) : mass (u-v) ≤ g := by
  change max (u.h-v.h) 0 + max (u.b-v.b) 0 + max (u.a-v.a) 0 + max (u.z-v.z) 0 ≤ g
  unfold valid total at hu hv
  omega

theorem Sharp.unique (ok : Sharp x y g) : Unique x y g := by
  intro u v hu hv a b
  apply equal.mp
  apply ok _ _ (bounded hu hv)
  simp [Kernel,diff,hu.1,hv.1,sub,a,b]

theorem realize (bal : total w = 0) (space : mass w ≤ g) :
    ∃ u v, valid u g ∧ valid v g ∧ u-v = w := by
  let u : Four := {positive w with z := max w.z 0 + (g-mass w)}
  have hu : valid u g := by
    dsimp [valid,u,positive,mass,total] at space ⊢
    omega
  refine ⟨u,u-w,hu,?_,?_⟩
  · refine ⟨by rw [diff,hu.1,bal,Int.sub_zero],?_⟩
    change 0 ≤ u.h-w.h ∧ 0 ≤ u.b-w.b ∧ 0 ≤ u.a-w.a ∧ 0 ≤ u.z-w.z
    dsimp [u,positive]
    omega
  apply Four.ext
  · change u.h-(u.h-w.h) = _
    omega
  · change u.b-(u.b-w.b) = _
    omega
  · change u.a-(u.a-w.a) = _
    omega
  change u.z-(u.z-w.z) = _
  omega

theorem Unique.sharp (ok : Unique x y g) : Sharp x y g := by
  rintro w ⟨bal,l,r⟩ bound
  obtain ⟨u,v,p,q,rfl⟩ := realize bal bound
  rw [sub] at l r
  exact equal.mpr (ok u v p q (by omega) (by omega))

theorem exactTest : Unique x y g ↔ Sharp x y g := by
  exact ⟨Unique.sharp,Sharp.unique⟩

def small (g t : Int) := -g ≤ t ∧ t ≤ g

theorem smallMass (bal : total v = 0) (h : small g v.h) (b : small g v.b)
    (a : small g v.a) (z : small g v.z) (hb : small g (v.h+v.b))
    (ha : small g (v.h+v.a)) (ba : small g (v.b+v.a)) : mass v ≤ g := by
  unfold small at *
  unfold total at bal
  dsimp [mass,total,positive]
  omega

end Pinwheel.Collective.Histogram
