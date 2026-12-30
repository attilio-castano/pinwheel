import Pinwheel.Collective.QuotaOffers
import Pinwheel.Collective.OptionsBridge

/-! With the same private sheets the lower and upper bounds meet for every
nontrivial threshold and many nonmonotone questions at 512 dates. -/
namespace Pinwheel.Collective.Quota

open Classical Conversation Crossing Formula

variable {X A : Type} {n m k r d : Nat} {q : Nat → Bool}

def Cost (n k m : Nat) (q : Nat → Bool) (s : Bool) (b : Nat) :=
  (∃ t, Solves (question n k m q) t ∧ t.depth = b ∧ (s → Both t)) ∧
    ∀ t, Solves (question n k m q) t → (s → Both t) → b ≤ t.depth

def quota (n r : Nat) : Nat → Bool := fun bad => decide (bad+r ≤ n)

def Tied (n k m b : Nat) := bits (small n k m) = b ∧ bits (full n k m) = b

variable {s : Bool} {b : Nat}

theorem price (pow : n = 2^d) (wide : 0 < k) (different : q 0 ≠ q n)
    (same : Tied n k m b) (s : Bool) : Cost n k m q s (b+s.toNat) := by
  have pos : 0 < n := pow.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  refine ⟨?_,?_⟩
  · rw [← same.2]; exact upper _ _ _ _ _
  rw [← same.1]
  exact fun _ => bound pos wide (Strong.endpoints pow different) s

theorem quota.separates (want : 0 < r) (fit : r ≤ n) : quota n r 0 ≠ quota n r n := by
  simp [quota,fit,want]

theorem eight : Tied 512 8 2 9511 := by
  unfold Tied small full bits
  decide +kernel

theorem twelve : Tied 512 12 2 14266 := by
  unfold Tied small full bits
  decide +kernel

theorem quota8 (want : 0 < r) (fit : r ≤ 512) (s : Bool) :
    Cost 512 8 2 (quota 512 r) s (9511+s.toNat) := by
  exact price (d := 9) rfl (by decide) (quota.separates want fit) eight s

theorem quota12 (want : 0 < r) (fit : r ≤ 512) (s : Bool) :
    Cost 512 12 2 (quota 512 r) s (14266+s.toNat) := by
  exact price (d := 9) rfl (by decide) (quota.separates want fit) twelve s

theorem sameFailure (x y : Table n k m) (i : Fin n) :
    bad k m (x i) (y i) ↔ ¬ Options.feasible (Options.mergeAll (Options.pair x y)) i := by
  apply not_congr
  exact forall_congr' (fun _ => Options.pair.cell.symm)

theorem tally.last (p : Fin (n+1) → Prop) :
    tally p = tally (fun i : Fin n => p i.castSucc) + (decide (p (Fin.last n))).toNat := by
  simp [tally,List.finRange_succ_last]
  rfl

theorem balance (p : Fin n → Prop) (z : Nat → Prop) (comp : ∀ i, p i ↔ ¬z i.val) :
    tally p + Options.hits z n = n := by
  induction n
  · simp [tally,Options.hits]
  rename_i n ih
  have sum := ih (fun i => p i.castSucc) (fun i => comp i.castSucc)
  rw [tally.last,Options.hits,Pooling.bit,propext (comp _),Fin.val_last]
  by_cases h : z n <;> simp [h] <;> omega

theorem sameQuota (x y : Table n k m) (z : Nat → Prop)
    (seen : ∀ i : Fin n, z i.val ↔ Options.feasible (Options.mergeAll (Options.pair x y)) i) :
    question n k m (quota n r) x y ↔ r ≤ Options.hits z n := by
  have sum := balance (fun i => bad k m (x i) (y i)) z
    (fun i => (sameFailure x y i).trans (not_congr (seen i).symm))
  simp only [question,ask,quota,decide_eq_true_eq]
  omega

end Pinwheel.Collective.Quota
