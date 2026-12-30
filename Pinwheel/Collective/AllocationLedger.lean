import Pinwheel.Collective.AllocationStable

/-! State global stability using only earlier requesters' real
allocations. The pipeline additionally moves inactive dummy windows. -/
namespace Pinwheel.Collective.Allocation

open Classical Ordinal
open Options (hits)
variable {n m j k i g c r t h : Nat} {x y z w : Stream} {b : Bid}

def Ledger (n : Nat) : Stream → List Bid → List Stream → Prop
  | _, [], [] => True
  | x, b::bs, a::rest => Stable n b x a ∧ Ledger n (remove x a) bs rest
  | _, _, _ => False

def awards (n : Nat) : Stream → List Bid → List Stream
  | _, [] => []
  | x, b::bs => clip n (b.win x) :: awards n (b.out x) bs

def Agree (n : Nat) (x y : Stream) := ∀ j, j < n → (x j ↔ y j)

theorem Agree.claim (eq : Agree n x y) (b : Bid) :
    clip n (b.win x) = clip n (b.win y) := by
  funext j
  by_cases lt : j < n
  · have card : hits (b.ask x) j = hits (b.ask y) j :=
      same (fun i le => and_congr (eq _ (Nat.lt_trans le lt)) Iff.rfl)
    simp only [clip,Bid.win,take,card]
    simp [Bid.ask,eq j lt]
  simp [clip,lt]

theorem Agree.next (eq : Agree n x y) (b : Bid) :
    Agree n (remove x (clip n (b.win y))) (b.out y) := by
  intro j lt
  simp [remove,clip,Bid.out,lt,eq j lt]

theorem solution (bs : List Bid) (rows : List Stream) (eq : Agree n x y) :
    Ledger n x bs rows ↔ rows = awards n y bs := by
  induction bs generalizing x y rows
  · cases rows <;> simp [Ledger,awards]
  rename_i b bs ih
  cases rows
  · simp [Ledger,awards]
  rename_i a rest
  rw [Ledger,awards,List.cons.injEq]
  constructor
  · rintro ⟨s,tail⟩
    have hit := s.unique.trans (eq.claim b)
    rw [hit] at tail
    exact ⟨hit,(ih _ (eq.next b)).mp tail⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨?_,(ih _ (eq.next b)).mpr rfl⟩
  rw [← eq.claim]
  exact stable _ _ _

theorem unique (n : Nat) (x : Stream) (bs : List Bid) (rows : List Stream) :
    Ledger n x bs rows ↔ rows = awards n x bs := by
  exact solution _ _ fun _ _ => Iff.rfl

end Pinwheel.Collective.Allocation
