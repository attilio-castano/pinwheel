import Pinwheel.Collective.SubscriptionBudget
import Pinwheel.Collective.StarsTight

/-! Embed a product of unequal stars into an alphabet of size u. Use only
the edges with legal endpoints. A bound on their number is enough. -/
namespace Pinwheel.Collective.Volunteer

open Stars Subscription

variable {u r k d a b c n m s t : Nat} {w xs ys : List Nat} {x y z : Name}
  {l : Family} {f : Name → Bool} {alt : Name → Name} {j : Int}
  {rs ts : List (Row n)} {p q : Arc}

def legal : List Nat → Name → Bool
  | [],[] => true
  | a::w,b::x => decide (b ≤ a) && legal w x
  | _,_ => false

def allowed (w : List Nat) (p : Arc) := legal w p.1 && legal w p.2

def upper (w : List Nat) (u : Nat) (x : Name) := (outgoing u x).filter (allowed w)

def lower (w : List Nat) (u : Nat) (z : Name) := (forks u z).filter (allowed w)

def Larger (w : List Nat) (u : Nat) := ∀ v ∈ w, v ≤ u

def target := [2,3,3,3,4]

theorem legal_iff : legal w x = true ↔ possible w x := by
  induction w generalizing x <;> cases x <;> simp_all [legal,possible]

theorem encloses (m : Larger w u) (h : possible w x) :
    possible (grid u w.length) x := by
  induction w generalizing x
  · exact h
  rename_i a w ih
  cases x
  · contradiction
  rw [possible] at h
  rw [List.length_cons,grid_succ]
  exact ⟨Nat.le_trans h.1 (m _ List.mem_cons_self),
    ih (fun _ p => m _ (List.mem_cons_of_mem _ p)) h.2⟩

end Pinwheel.Collective.Volunteer
