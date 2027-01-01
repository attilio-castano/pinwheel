import Pinwheel.Collective.SwitchLower
import Pinwheel.Collective.SelfClockMove

/-! Passive edits, with one optional input bit per change. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}

def Pull (c d : Frame) :=
  ∀ i, (d.gate i = true → c.gate i = true) ∧
    (c.drive i = true → d.drive i = true) ∧ (c.gate i = d.gate i ∨ c.drive i = d.drive i)

def Passive (p : Script) := ∀ z ∈ p, Pull z.1 z.2

structure Budget (K : Nat) (p : Script) (n : Nat) : Prop where
  safe : Passive p
  limit : edits K p ≤ n

def Stable (K : Nat) (p : Script) (i : Nat) :=
  Maps K (left p) i i 0 ∧ Maps K (right p) i i 0

def Choice (K : Nat) (p : Script) (i j : Nat) :=
  Maps K (left p) i i (fee i j) ∧ Maps K (right p) i j (fee i j)

theorem Budget.seq (u : Budget K l₁ n) (v : Budget K l₂ r) :
    Budget K (l₁ ++ l₂) (n+r) := by
  constructor
  · intro z hz
    exact (List.mem_append.mp hz).elim (u.safe z) (v.safe z)
  · simpa [edits] using Nat.add_le_add u.limit v.limit

theorem Budget.same (K : Nat) (c : Frame) : Budget K [(c,c)] 0 := by
  constructor
  · simp [Passive,Pull]
  · simp [edits,price,tests,edit]

theorem Budget.one (K : Nat) (a : Pull c d)
    (only : ∀ i, i ≠ j → c.gate i = d.gate i ∧ c.drive i = d.drive i) :
    Budget K [(c,d)] 1 := by
  refine ⟨by simpa [Passive] using a,?_⟩
  have sub : (List.range' 0 K).filter (edit c d) ⊆ [j] := by
    intro i hi
    by_cases e : i = j
    · simp [e]
    have eq := only i e
    have dif := (List.mem_filter.mp hi).2
    simp [edit,eq] at dif
  have nd := List.Pairwise.filter (edit c d) (List.nodup_range' (s:=0) (n:=K))
  simpa [edits,price,tests] using List.Nodup.length_le_of_subset nd sub

theorem Stable.seq (u : Stable K l₁ i) (v : Stable K l₂ i) : Stable K (l₁ ++ l₂) i := by
  simpa [Stable,left,right] using And.intro (u.1.seq v.1) (u.2.seq v.2)

theorem Stable.before (u : Stable K l₁ i) (v : Choice K l₂ i j) :
    Choice K (l₁ ++ l₂) i j := by
  simpa [Choice,left,right] using And.intro (u.1.seq v.1) (u.2.seq v.2)

theorem Choice.after (u : Choice K l₁ i j) (v : Stable K l₂ i) (w : Stable K l₂ j) :
    Choice K (l₁ ++ l₂) i j := by
  simpa [Choice,left,right] using And.intro (u.1.seq v.1) (u.2.seq w.2)

theorem Stable.fixed (u : Stable K l₁ i) : Choice K l₁ i i := by
  simpa [Choice,Stable,fee] using u

theorem unchanged (K i : Nat) : Stable K [] i := by
  exact ⟨rfl,rfl⟩

theorem emptyBudget (K : Nat) : Budget K [] 0 := by
  exact ⟨by simp [Passive],Nat.le_refl _⟩

end Pinwheel.Collective.Switch
