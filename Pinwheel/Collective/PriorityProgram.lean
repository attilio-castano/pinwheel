import Pinwheel.Collective.AnchorLower
import Pinwheel.Collective.ElectionClocks

/-! Emit one priority or flag query per level on a shared clock. -/
namespace Pinwheel.Collective.Priority

open Inhibit Election Alphabet Radix

variable {ι : Type} {g : Group ι} {s : States ι} {i j : ι}
  {n w k t x y z l b : Nat} {r : Nat → Nat}

structure Entry where
  rank : Nat
  payload : Nat

variable {p : ι → Entry}

def slot (r : Nat → Nat) (p : ι → Entry) (k : Nat) : Round ι :=
  ⟨fun i => (base r (p i).rank).testBit k,
   fun i => decide (k < r (p i).rank),fun i => (p i).payload.testBit k⟩

/-- Most significant first, the last column having level k. -/
def block (r : Nat → Nat) (p : ι → Entry) (k : Nat) : Nat → List (Round ι)
  | 0 => []
  | w+1 => slot r p (k+w) :: block r p k w

def code (r : Nat → Nat) (p : ι → Entry) (w : Nat) := block r p 0 w

def Inside (p : ι → Entry) (g : Group ι) (n : Nat) := ∀ i ∈ g, (p i).rank < n

def Top (p : ι → Entry) (g : Group ι) (i : ι) :=
  i ∈ g ∧ ∀ j ∈ g, (p j).rank ≤ (p i).rank

theorem size (r : Nat → Nat) (p : ι → Entry) (k w : Nat) : (block r p k w).length = w := by
  induction w <;> simp [block, *]

theorem code_size (r : Nat → Nat) (p : ι → Entry) (w : Nat) : (code r p w).length = w := by
  exact size _ _ _ _

theorem divide (r : Nat → Nat) (p : ι → Entry) (k w : Nat) :
    code r p (k+w) = block r p k w ++ code r p k := by
  induction w
  · simp [block]
  rename_i w ih
  change block r p 0 (k+w+1) = _
  rw [block,Nat.zero_add]
  change slot r p (k+w) :: code r p (k+w) = _
  rw [ih,block,List.cons_append]

theorem slot_at (r : Nat → Nat) (p : ι → Entry) (k w : Nat) :
    code r p (k+1+w) = block r p (k+1) w ++ slot r p k :: code r p k := by
  rw [divide]
  simp only [code,block,Nat.zero_add]

theorem digit (x i : Nat) : (x.testBit i).toNat = x/2^i%2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x/2^i) with e|e <;> simp [e]

theorem number (r : Nat → Nat) (p : ι → Entry) (k w : Nat) (i : ι) :
    score (keys (block r p k w)) i = (base r (p i).rank / 2^k) % 2^w := by
  induction w
  · simp [block,keys,score,Radix.read,value,Nat.mod_one]
  rename_i w ih
  have len : (keys (block r p k w)).length = w := by simp [keys,size]
  rw [block]
  change score ((slot r p (k+w)).key :: keys (block r p k w)) i = _
  rw [score_cons,ih,len,Nat.pow_succ,Nat.mod_mul,Nat.div_div_eq_div_mul,← Nat.pow_add]
  simp only [slot,digit,Nat.add_comm]

end Pinwheel.Collective.Priority
