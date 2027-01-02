import Pinwheel.Collective.StarsForced
import Pinwheel.Collective.SubscriptionFrontier

/-! Maximal flexibility under an arbitrary schedule of at most 25 invitation
slots. A participant is counted once, even if it has several spare letters. -/
namespace Pinwheel.Collective.Stars

open Subscription

variable {n s c : Nat} {rs : List (Row n)}

def Supports (s n c : Nat) :=
  ∃ rs : List (Row n), Isolates rs ∧ cost (widths rs) ≤ s ∧ c ≤ volunteers rs

theorem forced_price (h : Isolates rs) (e : cost (widths rs) ≤ 25) (q : 378 < n) :
    8*n + volunteers rs ≤ 3240 := by
  exact five_rows h (force_schedule h e q)

theorem range_exists (lo : 360 ≤ n) (hi : n ≤ 405) : Supports 25 n (8*(405-n)) := by
  let g := 405-n
  have h : g ≤ 45 := by unfold g; omega
  obtain ⟨t,v,y⟩ := curve h
  have e : n = seats g := by unfold g at *; omega
  suffices Supports 25 (seats g) (8*g) from
    Eq.mp (congrArg (fun i => Supports 25 i (8*g)) e.symm) this
  obtain ⟨b,q⟩ := t (fun _ => true)
  exact ⟨_,b,by rw [q]; decide,Nat.le_of_eq y.symm⟩

theorem tradeoff (q : 378 < n) :
    Supports 25 n c ↔ 8*n + c ≤ 3240 := by
  constructor
  · rintro ⟨rs,p,e,m⟩
    have := forced_price p e q
    omega
  intro b
  obtain ⟨rs,p,e,m⟩ := range_exists (n:=n) (by omega) (by omega)
  exact ⟨rs,p,e,by omega⟩

theorem exact_fleet : Supports 25 400 c ↔ c ≤ 40 := by
  rw [tradeoff (by decide)]
  omega

end Pinwheel.Collective.Stars
