import Pinwheel.Collective.CancelDemand

/-! The worst possible cost of preserving the identity of a parity witness. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

theorem sharp (nod : xs.Nodup) (d : 2 ≤ xs.length) :
    ∃ w : List (Action ι), duels w ∧ w.length = worst xs.length ∧ Small w xs ∧
      ∀ v, Small v xs → same w v xs → worst xs.length ≤ v.length := by
  classical
  cases xs
  · simp at d
  rename_i x xs
  obtain ⟨y,_,w,solo,all,hard⟩ := chain nod (by intro e; simp [e] at d)
  have h := solo.small all
  obtain ⟨q,du,l,sm,eq⟩ := compress h nod d
  have link := (interface h sm).mpr eq
  refine ⟨q,du,l,sm,?_⟩
  intro v g e
  have respect : sufficesFor w v (x::xs) :=
    fun i j k t f => (e i j k t).mp ((link i j k t).mp f)
  have := hard v (fun _ a _ b => g.hit a b) respect
  omega

theorem quadratic (n : Nat) : 2 * worst (n+2) = (n+1)*n + 2 := by
  rw [cost_turn]
  have := Admit.triangular (n+1)
  simp only [worst,Admit.edges,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
  omega

end Pinwheel.Collective.Cancel
