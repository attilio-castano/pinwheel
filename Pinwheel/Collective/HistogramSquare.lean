import Pinwheel.Collective.HistogramKernel

/-! Normalize an axis using only the two endpoints. Both axes
then have at least one interior point, with the same uniqueness test. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}

def InBox (k t : Int) := 0 ≤ t ∧ t ≤ k
def Inside (k t : Int) := 0 < t ∧ t < k

def Box (k : Int) (v : Four) :=
  InBox k v.h ∧ InBox k v.b ∧ InBox k v.a ∧ InBox k v.z

def Inner (k : Int) (v : Four) :=
  Inside k v.h ∨ Inside k v.b ∨ Inside k v.a ∨ Inside k v.z

def Fine (k : Int) (x : Four) := Box k x ∧ Inner k x

def squash (x : Four) : Four :=
  ⟨if x.h = 0 then 1 else 2,if x.b = 0 then 1 else 2,
    if x.a = 0 then 1 else 2,if x.z = 0 then 1 else 2⟩

def Refines (x y : Four) := ∀ w, total w = 0 → dot y w = 0 → dot x w = 0

def limit (k : Int) := k*k + (k-1)*(k-1)

theorem compress (b : InBox k i) (h : ¬ Inside k i) :
    i = k * ((if i = 0 then 1 else 2) - 1) := by
  unfold InBox Inside at *
  split <;> simp_all
  omega

theorem squash_fine (x : Four) (size : 3 ≤ k) : Fine k (squash x) := by
  dsimp [Fine,Box,Inner,InBox,Inside,squash]
  split <;> split <;> split <;> split <;> omega

theorem normalize (size : 3 ≤ k) (ok : Box k x) :
    ∃ y, Fine k y ∧ Refines x y := by
  by_cases yes : Inner k x
  · exact ⟨x,⟨ok,yes⟩,fun _ _ eq => eq⟩
  refine ⟨squash x,squash_fine x size,?_⟩
  have h : x.h = k * ((squash x).h - 1) := compress ok.1 (fun e => yes (.inl e))
  have b : x.b = k * ((squash x).b - 1) := compress ok.2.1 (fun e => yes (.inr (.inl e)))
  have a : x.a = k * ((squash x).a - 1) := compress ok.2.2.1
    (fun e => yes (.inr (.inr (.inl e))))
  have z : x.z = k * ((squash x).z - 1) := compress ok.2.2.2
    (fun e => yes (.inr (.inr (.inr e))))
  intro w bal eq
  have cost : dot x w = k * (dot (squash x) w - total w) := by
    unfold dot total
    rw [h,b,a,z]
    grind
  rw [cost,eq,bal]
  simp

theorem Sharp.transport {a b : Four} (ok : Sharp x y g)
    (left : Refines x a) (right : Refines y b) : Sharp a b g := by
  rintro w ⟨bal,l,r⟩
  exact ok w ⟨bal,left w bal l,right w bal r⟩

end Pinwheel.Collective.Histogram
