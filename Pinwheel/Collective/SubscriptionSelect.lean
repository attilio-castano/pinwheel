import Pinwheel.Collective.SubscriptionAudience
import Pinwheel.Collective.StarsGates

/-! The same dispatch compiler sees either one unconditional addressee,
one set of volunteers, or all forty possible volunteers at once. -/
namespace Pinwheel.Collective.Subscription

open Stars
open Dispatch (admit sole overheadOf)

variable {n g : Nat} {i j : Fin (seats g)} {p : Fin (seats g) → Bool} {y : Name}

def dialed (rs : List (Row n)) (i : Fin n) := admit (fun _ => true) (calls rs i)

theorem cost_one : overheadOf (calls (phone g p) j) = 25 := by
  rw [price_call,phone,program,dial_price]
  rfl

theorem cost_group : overheadOf (calls (page g p y) j) = 25 := by
  rw [price_call,page,program,dial_price]
  rfl

theorem selected : dialed (phone g p) j = sole j := by
  exact exactly.mp ((book g).dial_one p) j

theorem selected_group (q : y ∈ reservedNames g) :
    dialed (page g p y) j i = true ↔ p i = true ∧ i ∈ group g y := by
  simp [dialed,admit_iff,local_group q,group]

theorem selected_aggregate (p : Fin (seats 5) → Bool) (i j : Fin (seats 5)) :
    dialed (page 5 p beacon) j i = true ↔ p i = true ∧ alternates 5 i ≠ homes 5 i := by
  simp [dialed,admit_iff,(live.2.2 p).2 i j]

end Pinwheel.Collective.Subscription
