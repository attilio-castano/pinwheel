import Pinwheel.Collective.InhibitClear

/-! Sequential specification. Only the later endpoint needs the edge. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat}

abbrev Graph := Nat → Nat → Bool
abbrev Request := Nat → Bool
variable {e : Graph} {r : Request}

def conflict (e : Graph) (later earlier : Nat) :=
  decide (earlier < later) && e later earlier

def blocked (e : Graph) (h : List Nat) (j : Nat) := h.any (conflict e j)
def admit (e : Graph) (r : Request) (h : List Nat) (j : Nat) := r j && !blocked e h j
def add (v : Bool) (j : Nat) (h : List Nat) := if v then j::h else h

def greedy (e : Graph) (r : Request) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let h := greedy e r n
    add (admit e r h n) n h

/-- Every requested vertex is either admitted or blocked by an earlier admission. -/
def Maximal (e : Graph) (r : Request) (n : Nat) (h : List Nat) : Prop :=
  ∀ j, j ∈ h ↔ j < n ∧ r j = true ∧ ∀ i, i ∈ h → i < j → e j i = false

theorem mem_add {v : Bool} {h : List Nat} :
    i ∈ add v j h ↔ (v = true ∧ i = j) ∨ i ∈ h := by
  cases v <;> simp [add]

theorem chosen {h : List Nat} :
    admit e r h j = true ↔ r j = true ∧ ∀ i, i ∈ h → i < j → e j i = false := by
  simp [admit,blocked,conflict]

theorem maximal (e : Graph) (r : Request) (n : Nat) :
    Maximal e r n (greedy e r n) := by
  induction n
  · simp [Maximal,greedy]
  rename_i n ih
  intro j
  rw [greedy]
  simp only [mem_add,chosen]
  have old := ih j
  grind

theorem nodup (e : Graph) (r : Request) (n : Nat) : (greedy e r n).Nodup := by
  induction n
  · exact List.nodup_nil
  rename_i n ih
  have no : n ∉ greedy e r n := fun h => (Nat.lt_irrefl _) ((maximal e r n n).mp h).1
  rw [greedy]
  unfold add
  split <;> simp [ih,no]

theorem old {m n j : Nat} (earlier : j < m) (le : m ≤ n) :
    j ∈ greedy e r n ↔ j ∈ greedy e r m := by
  induction le
  · rfl
  · rename_i k le ih
    rw [greedy]
    simp only [mem_add]
    grind

theorem member (e : Graph) (r : Request) (lt : j < n) :
    j ∈ greedy e r n ↔ admit e r (greedy e r j) j = true := by
  rw [old (Nat.lt_succ_self j) lt,greedy]
  have no : j ∉ greedy e r j := fun h => (Nat.lt_irrefl _) ((maximal e r j j).mp h).1
  simp [mem_add,no]

end Pinwheel.Collective.Admit
