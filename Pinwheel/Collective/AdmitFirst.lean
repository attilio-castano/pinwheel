import Pinwheel.Collective.AdmitJob

/-! The first earlier conflicting admission, using n as the sentinel for no conflict. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

def first (e : Graph) (r : Request) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if blocked e (greedy e r (n+1)) i then first e r i n else n+1

def Cuts (e : Graph) (r : Request) (n i j : Nat) :=
  j ∈ greedy e r n ∧ j < i ∧ e i j = true

theorem blocked_iff : blocked e (greedy e r n) i ↔ ∃ j, Cuts e r n i j := by
  simp [blocked,Cuts,conflict]

theorem cut_step : Cuts e r (n+1) i j ↔
    Cuts e r n i j ∨ (admit e r (greedy e r n) n ∧ j = n ∧ j < i ∧ e i j) := by
  simp only [Cuts,greedy,mem_add]
  grind

theorem persists (h : blocked e (greedy e r n) i) :
    blocked e (greedy e r (n+1)) i := by
  obtain ⟨j,c⟩ := blocked_iff.mp h
  exact blocked_iff.mpr ⟨j,cut_step.mpr (.inl c)⟩

theorem le (e : Graph) (r : Request) (i n : Nat) : first e r i n ≤ n := by
  induction n
  · exact Nat.le_refl _
  rw [first]
  split <;> omega

theorem deadline (e : Graph) (r : Request) (i n : Nat) :
    first e r i n < n ↔ blocked e (greedy e r n) i := by
  cases n
  · simp [greedy,blocked]
  · rename_i n
    have := le e r i n
    rw [first]
    split <;> simp_all <;> omega

theorem sentinel (e : Graph) (r : Request) (i n : Nat) :
    first e r i n = n ↔ blocked e (greedy e r n) i = false := by
  have := le e r i n
  have iff := deadline e r i n
  grind

theorem earliest (e : Graph) (r : Request) (i n : Nat) :
    (first e r i n < n → Cuts e r n i (first e r i n)) ∧
    ∀ j, Cuts e r n i j → first e r i n ≤ j := by
  induction n
  · simp [first,Cuts,greedy]
  rename_i n ih
  have p := le e r i n
  constructor
  · intro before
    have h := (deadline e r i (n+1)).mp before
    rw [first,if_pos h,cut_step]
    by_cases early : first e r i n < n
    · exact .inl (ih.1 early)
    have same : first e r i n = n := by omega
    have none := (sentinel e r i n).mp same
    obtain ⟨j,x⟩ := blocked_iff.mp h
    rcases cut_step.mp x with old|new
    · exact absurd (blocked_iff.mpr ⟨j,old⟩) (by simp [none])
    · right
      rw [same]
      simpa [new.2.1] using new
  · intro j cut
    have h := blocked_iff.mpr ⟨j,cut⟩
    rw [first,if_pos h]
    exact (cut_step.mp cut).elim (ih.2 j) (fun e => e.2.1.symm ▸ p)

theorem self (e : Graph) (r : Request) (lt : i < n) :
    i ∈ greedy e r n ↔ r i ∧ first e r i n = n := by
  rw [maximal e r n i,sentinel]
  simp [blocked,conflict,lt]

end Pinwheel.Collective.Admit
