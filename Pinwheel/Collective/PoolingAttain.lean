import Pinwheel.Collective.PoolingOffer

/-! The same code attains the minimum number of observations,
the minimum number of thresholds and the minimum number of wires. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

variable (first : Fin n → Fin k → Fin m)

def observationsAt (s : Sheet n k m) (l : Point n k m) (t : Nat) :=
  t ≤ height first l ∧
    ∀ u, (place first u).1 = l → (place first u).2.val < t → flag s u

theorem observationsAt.read (p : Plan n k m → Prop) (hit : ∃ x, p x) :
    observationsAt first (resolve p) = Read (offer first) p := by
  funext l t
  apply propext
  have check (u : Key n k m) (y : Plan n k m) :
      (place first u).2.val < offer first y (place first u).1 ↔ has y u :=
    (expand.on _).symm.trans (offer.flags first u)
  constructor
  · rintro ⟨room,all⟩ x mem
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨u,eq⟩ := place.all first ⟨l,⟨offer first x l,Nat.lt_of_lt_of_le small room⟩⟩
    have used := all u (by rw [eq]) (by rw [eq]; exact small)
    have lt := (check u x).mpr ((resolve.flags _).mp used x mem)
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  intro on
  obtain ⟨x,mem⟩ := hit
  refine ⟨Nat.le_trans (on x mem) (offer.bound first x l),?_⟩
  rintro u rfl lt
  exact (resolve.flags _).mpr (fun y hy => (check u y).mp (Nat.lt_of_lt_of_le lt (on y hy)))

theorem offer.reachable : Few (Pooling.reachable (offer first)) ((2^m+1)^(n*k)) := by
  apply Pairs.cover (sheets n k m) (observationsAt first)
  rintro _ ⟨p,hit,rfl⟩
  exact ⟨resolve p,observationsAt.read first p hit⟩

theorem attain (three : 3 ≤ k) :
    Bounded (offer first) (height first) ∧ Enough (offer first) incl accepts ∧
    Few (fun _ : Point n k m => True) (n*k*m) ∧
    Few (fun _ : Mark (height first) => True) (n*k*(m+1)) ∧
    Few (reachable (offer first)) ((2^m+1)^(n*k)) ∧
    Many (livePair (offer first)) ((2^m+1)^(n*k)) := by
  have ok := reduced.sufficient (offer.emb first)
  exact ⟨offer.bound first,ok,fit (points _ _ _) (Nat.le_refl _),offer.uses first,
    offer.reachable first,(offer.bound first).observations three ok (offer.uses first)⟩

end Pinwheel.Collective.Pooling
