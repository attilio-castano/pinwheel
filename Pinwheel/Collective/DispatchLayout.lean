import Pinwheel.Collective.DispatchLocal
import Pinwheel.Collective.RadixXor

/-! Choose comparison widths directly from the number of vehicles. Once the set of
jobs to count is fixed, no schedule of the same contests can use fewer slots. -/
namespace Pinwheel.Collective.Dispatch

variable {n s j k : Nat} {pick : Word} {f : Nat → Format n s}

def auto (n s : Nat) (use : Bool) :=
  if use then marked n s (Radix.bits n) else dense n s (Radix.bits (n+1))

def layout (n s : Nat) (pick : Word) (j : Nat) := auto n s (pick j)

theorem bound_id (n : Nat) : n < 2^(Radix.bits n) := by
  cases n
  · decide
  · simpa [Radix.bits] using Nat.lt_log2_self (n:=_+1)

theorem assembled (h : 0 < s) : Supports (layout n s pick) pick := by
  constructor
  · intro i
    cases e : pick i <;> simp [layout,auto,e]
    · exact compact h (bound_id _)
    exact packed h (bound_id _)
  intro i e
  simpa [layout,auto,e] using tagged h (bound_id n)

theorem cheapest (m : 0 < n) (h : Supports f pick) :
    (layout n s pick j).width ≤ (f j).width := by
  have q := (h.all j).exact
  cases e : pick j
  · simpa [layout,auto,e,Radix.bits] using
    dense_optimal q (Nat.log2_self_le (Nat.succ_ne_zero _)) ⟨0,m⟩
  have y := h.some j e
  obtain ⟨d,l⟩ : ∃ d, (f j).width = d+1 := by
    exact ⟨_,(Nat.sub_add_cancel (h.all j).pos).symm⟩
  simpa [layout,auto,e,Radix.bits,Nat.ne_of_gt m] using
    optimal q l (Nat.zero_le _) y.bidFlag (Nat.log2_self_le (Nat.ne_of_gt m))

theorem least (m : 0 < n) (h : Supports f pick) :
    slots (layout n s pick) j k ≤ slots f j k := by
  induction k generalizing j
  · exact Nat.le_refl 0
  rename_i k ih
  exact Nat.add_le_add (Nat.succ_le_succ (cheapest m h)) ih

theorem eight_jobs : slots (layout 400 16 (fun j => j == 7)) 0 8 = 209 := by
  decide +kernel

theorem fleet_limit (send : Matrix 400 16 → Admit.Message k)
    (read : Fin 400 → (Nat → Price 16) → Admit.Message k → Bool)
    (ok : ∀ x v d, read v d (send x) = staffed x (sole v) (fun j => some (d j)) 7) :
    6*(28*(1+25+slots (layout 400 16 (fun j => j == 7)) 0 8)+1863) + 542 ≤ k := by
  rw [eight_jobs]
  have b := vacancy (k:=7) send read ok
  omega

end Pinwheel.Collective.Dispatch
