import Pinwheel.Collective.CadenceRuns

/-! Exact minimum repairs both separately and simultaneously. -/
namespace Pinwheel.Collective.Cadence

open Cycle Stages

variable {k d q r i j m n : Nat} {u w : List Bool} {b : Bool} {f : Nat → Nat}

/-- A repair may withdraw a grant. It may never grant a vetoed slot. -/
inductive Repair : List Bool → List Bool → Prop
  | nil : Repair [] []
  | cons {w u : List Bool} {a b : Bool} : (b = false → a = false) →
      Repair w u → Repair (a::w) (b::u)

def loss (k : Nat) (w : List Bool) := w.count false - served k 0 w

theorem Repair.old (h : Repair w u) (hi : u[i]? = some false) : w[i]? = some false := by
  induction h generalizing i
  · simp at hi
  rename_i a _ ih
  cases i
  · exact congrArg some (a (Option.some.inj hi))
  exact ih hi

theorem Repair.le (h : Repair w u) (pos : 0 < k) : served k 0 u ≤ served k 0 w := by
  obtain ⟨g,s⟩ := (maximum pos u _).mpr (Nat.le_refl _)
  exact (maximum pos _ _).mp ⟨g,fun i hi => h.old (s.free i hi),s.label,s.order⟩

theorem fixable (valid : q < k) (div : k ∣ n+q) (w : List Bool) :
    ∃ u, Repair w u ∧ k ∣ runs n u ∧ u.count false = served k q w := by
  induction w generalizing q n
  · exact ⟨[],.nil,Nat.dvd_zero _,by simp [served,hits]⟩
  rename_i b w ih
  by_cases grant : q = 0 ∧ b = false
  · obtain ⟨rfl,rfl⟩ := grant
    obtain ⟨v,rep,dvd,used⟩ := ih (n := 0) valid (Nat.dvd_zero _)
    refine ⟨false::v,.cons id rep,?_,?_⟩
    · exact Nat.dvd_gcd div dvd
    rw [first valid]
    simp [used,Nat.add_comm]
  obtain ⟨u,h,g,c⟩ := ih (turn valid) (keep valid div)
  refine ⟨true::u,.cons (by simp) h,g,?_⟩
  rw [pass valid (b := b) (by cases b <;> simp_all)]
  simpa using c

theorem minimum (pos : 0 < k) (w : List Bool) (b : Nat) :
    loss k w ≤ b ↔ ∃ u, Repair w u ∧ k ∣ runs 0 u ∧ w.count false - u.count false ≤ b := by
  constructor
  · intro h
    obtain ⟨u,edit,dvd,count⟩ := fixable (n := 0) pos (Nat.dvd_zero _) w
    exact ⟨u,edit,dvd,by rw [count]; exact h⟩
  rintro ⟨u,h,dvd,cap⟩
  have le := h.le pos
  rw [(clean pos u).mpr dvd] at le
  unfold loss
  omega

theorem simultaneous (a : 0 < k) (d' : 0 < d) (w : List Bool) (b : Nat) :
    loss (k.lcm d) w ≤ b ↔
      ∃ u, Repair w u ∧ (k ∣ runs 0 u ∧ d ∣ runs 0 u) ∧ w.count false - u.count false ≤ b := by
  simp only [minimum (Nat.lcm_pos a d'),Nat.lcm_dvd_iff]

end Pinwheel.Collective.Cadence
