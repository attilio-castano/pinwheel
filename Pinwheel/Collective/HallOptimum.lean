import Pinwheel.Collective.HallLift

/-! Matching and Hall witness agree exactly. The hypotheses concern
the order of the input interests. Capacities and supply are arbitrary. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}

def Optimal (n : Nat) (x : Allocation.Stream) (bs : List Bid) (rows : List Allocation.Stream) :=
  Feasible n x bs rows ∧ ∀ other, Feasible n x bs other → filled n other ≤ filled n rows

def Deficiency (n : Nat) (x : Allocation.Stream) (bs : List Bid) (d : Nat) :=
  (∃ p w, Cut bs p w ∧ w = d + hits (both x p) n) ∧
  ∀ p w, Cut bs p w → w ≤ d + hits (both x p) n

theorem empty (x : Allocation.Stream) (n : Nat) :
    hits (both x (fun _ => False)) n = 0 := by
  induction n
  · rfl
  rename_i n ih
  simp [hits,ih,both,Pooling.bit]

theorem Ordered.witness (ordered : Ordered n bs) (x : Allocation.Stream) :
    ∃ p w, Cut bs p w ∧ w = loss n x bs + hits (both x p) n := by
  induction bs generalizing x
  · exact ⟨_,_,.nil,by rw [loss,empty]⟩
  rename_i b bs ih
  obtain ⟨all,rest⟩ := ordered
  obtain ⟨p,w,cut,eq⟩ := ih rest (b.out x)
  by_cases pick : Include n b x p
  · refine ⟨_,_,cut.add,?_⟩
    have bound := (stable b x n).quota
    rw [clipped _ (Nat.le_refl _)] at bound
    rw [loss,pick.add (cut.gamma all),short]
    omega
  refine ⟨_,_,cut.skip,?_⟩
  rw [loss,(skip pick).1,(skip pick).2,Nat.zero_add,eq]

theorem Ordered.maximum (ordered : Ordered n bs) (x : Allocation.Stream) :
    Optimal n x bs (awards n x bs) ∧ Deficiency n x bs (loss n x bs) := by
  have cut := ordered.witness x
  have correct := allocation n x bs
  have exactCount := paid n x bs
  refine ⟨⟨correct,?_⟩,cut,?_⟩
  · intro other good
    obtain ⟨_,_,s,eq⟩ := cut
    have := s.bound good
    omega
  intro p w s
  have := s.bound correct
  omega

end Pinwheel.Collective.Hall
