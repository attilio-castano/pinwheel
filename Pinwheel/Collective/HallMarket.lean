import Pinwheel.Collective.AllocationSystem

/-! A Hall witness selects a subset of requesters, summing their
capacities and unioning their interest sets. No graph libraries. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}

def both (x y : Allocation.Stream) (i : Nat) := x i ∧ y i
def either (x y : Allocation.Stream) (i : Nat) := x i ∨ y i

inductive Cut : List Bid → Allocation.Stream → Nat → Prop
  | nil : Cut [] (fun _ => False) 0
  | skip {bs : List Bid} {p : Allocation.Stream} {w : Nat} {b : Bid} :
      Cut bs p w → Cut (b::bs) p w
  | add {bs : List Bid} {p : Allocation.Stream} {w : Nat} {b : Bid} :
      Cut bs p w → Cut (b::bs) (either b.wants p) (b.cap+w)

def capacity (bs : List Bid) := (bs.map Bid.cap).sum

noncomputable def filled (n : Nat) (rows : List Allocation.Stream) :=
  (rows.map fun a => hits a n).sum

noncomputable def loss (n : Nat) : Allocation.Stream → List Bid → Nat
  | _, [] => 0
  | x, b::bs => short b x n + loss n (b.out x) bs

def Feasible (n : Nat) : Allocation.Stream → List Bid → List Allocation.Stream → Prop
  | _, [], [] => True
  | x, b::bs, a::rest =>
    (∀ i, a i → i < n ∧ b.ask x i) ∧ hits a n ≤ b.cap ∧ Feasible n (remove x a) bs rest
  | _, _, _ => False

def Gamma (n : Nat) (a p : Allocation.Stream) :=
  ∀ j k, j < k → k < n → a j → a k → p j → p k

def Ordered (n : Nat) : List Bid → Prop
  | [] => True
  | b::bs => (∀ a ∈ bs, Gamma n b.wants a.wants) ∧ Ordered n bs

theorem Cut.gamma (cut : Cut bs p w) (all : ∀ a ∈ bs, Gamma n z a.wants) :
    Gamma n z p := by
  induction cut
  · exact fun _ _ _ _ _ _ no => False.elim no
  · rename_i ih
    exact ih fun a h => all a (List.mem_cons_of_mem _ h)
  rename_i bs p w b sub ih
  intro j k lt fit aj ak on
  rcases on with left|right
  · exact Or.inl (all _ List.mem_cons_self j k lt fit aj ak left)
  exact Or.inr (ih (fun a h => all a (List.mem_cons_of_mem _ h)) j k lt fit aj ak right)

theorem feasible (ok : Ledger n x bs rows) : Feasible n x bs rows := by
  induction bs generalizing x rows
  · cases rows <;> exact ok
  rename_i b bs ih
  cases rows
  · exact ok
  exact ⟨ok.1.valid,ok.1.quota,ih ok.2⟩

theorem allocation (n : Nat) (x : Allocation.Stream) (bs : List Bid) :
    Feasible n x bs (awards n x bs) := by
  exact feasible ((Allocation.unique _ _ _ _).mpr rfl)

theorem paid (n : Nat) (x : Allocation.Stream) (bs : List Bid) :
    loss n x bs + filled n (awards n x bs) = capacity bs := by
  induction bs generalizing x
  · rfl
  rename_i b bs ih
  have bound := (stable b x n).quota
  rw [clipped _ (Nat.le_refl _)] at bound
  have rest := ih (b.out x)
  simp only [loss,awards,filled,capacity,List.map_cons,List.sum_cons,
    clipped _ (Nat.le_refl _),short] at rest ⊢
  omega

end Pinwheel.Collective.Hall
