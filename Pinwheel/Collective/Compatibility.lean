import Pinwheel.Collective.Blackboard

/-! Each person can need an item, remain neutral or supply it.
Every need must be covered. A single supplier covers all needs
for that item. -/
namespace Pinwheel.Collective.Compatibility

open Blackboard

inductive Role
  | need | neutral | supply
  deriving DecidableEq, Repr

abbrev Local (k : Nat) := Fin k → Role
abbrev Profile (r k : Nat) := Input r (Local k)

variable {r k w d : Nat}

def Good (x : Profile r k) :=
  ∀ j, (∃ i, x i j = .need) → ∃ i, x i j = .supply

def next (x : Fin ((r+1)^(k+1))) : Fin ((r+1)^k) :=
  ⟨x.val / (r+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr (by rw [← Nat.pow_succ]; exact x.isLt)⟩

def digits (r : Nat) : (k : Nat) → Fin ((r+1)^k) → Fin k → Fin (r+1)
  | 0, _ => Fin.elim0
  | k+1, x => Fin.cases ⟨x.val % (r+1), Nat.mod_lt _ (Nat.succ_pos r)⟩ (digits r k (next x))

theorem digits_injective (r k : Nat) : Function.Injective (digits r k) := by
  induction k
  · intro x y _
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    simp at hx hy
    omega
  rename_i k ih
  intro x y eq
  have first : x.val % (r+1) = y.val % (r+1) := congrArg Fin.val (congrFun eq 0)
  have tail : next x = next y := ih (funext fun j => congrFun eq j.succ)
  have q : x.val / (r+1) = y.val / (r+1) := congrArg Fin.val tail
  apply Fin.ext
  have div := Nat.div_add_mod x.val (r+1)
  rw [q, first, Nat.div_add_mod] at div
  exact div.symm

/-- The last digit marks an all-neutral column. Otherwise
its owner is the only supplier and everybody else needs it. -/
def supply (v : Fin k → Fin (r+1)) : Profile r k :=
  fun i j => if (v j).val = r then .neutral
             else if (v j).val = i.val then .supply else .need

theorem helps (v : Fin k → Fin (r+1)) (j : Fin k) (i : Fin r) :
    supply v i j = .supply ↔ (v j).val = i.val := by
  unfold supply
  split <;> grind

theorem accept (v : Fin k → Fin (r+1)) : Good (supply v) := by
  rintro j ⟨i, h⟩
  have yes : (v j).val < r := by unfold supply at h; split at h <;> grind
  exact ⟨⟨_, yes⟩, (helps _ _ _).mpr rfl⟩

theorem forced {v z : Fin k → Fin (r+1)} (two : 2 ≤ r)
    (safe : ∀ i, Good (replace (supply v) (supply z) i)) (j : Fin k)
    (i : Fin r) (eq : (v j).val = i.val) : (z j).val = i.val := by
  obtain ⟨other, different⟩ : ∃ k : Fin r, k ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, by intro e; have := congrArg Fin.val e; simp at this; omega⟩
    exact ⟨⟨0, by omega⟩, by intro e; have := congrArg Fin.val e; simp at this; omega⟩
  have demand : replace (supply v) (supply z) i other j = .need := by
    rw [replace, if_neg different]
    simp [supply, eq, Nat.ne_of_lt i.isLt, show i.val ≠ other.val by omega]
  obtain ⟨a, answer⟩ := safe i j ⟨other, demand⟩
  unfold replace at answer
  split at answer
  · subst a
    exact (helps _ _ _).mp answer
  have := (helps _ _ _).mp answer
  omega

theorem distinct {v z : Fin k → Fin (r+1)} (two : 2 ≤ r)
    (f : ∀ i, Good (replace (supply v) (supply z) i))
    (g : ∀ i, Good (replace (supply z) (supply v) i)) : v = z := by
  funext j
  apply Fin.ext
  by_cases h : (v j).val < r
  · exact (forced two f j ⟨_, h⟩ rfl).symm
  by_cases k : (z j).val < r
  · exact forced two g j ⟨_, k⟩ rfl
  omega

/-- The common answer may be computed separately by the
parties. The choice of contributors can change after every bit. -/
theorem lower {u : Plan r (Local k)} (two : 2 ≤ r) (some : 0 < k)
    (ok : u.Correct Good) (room : Plan.fits w u d) : (r+1)^k < (w+1)^d := by
  let nobody : Profile r k := fun _ _ => .need
  have no : ¬Good nobody := by
    intro h
    obtain ⟨i, yes⟩ := h ⟨0, some⟩ ⟨⟨0, by omega⟩, rfl⟩
    contradiction
  refine Plan.strict (fun i => supply (digits r k i)) (fun _ => accept _) ?_ no two ok room
  exact fun _ _ f g => digits_injective r k (distinct two f g)

theorem wired {u : Plan r (Local k)} (two : 2 ≤ r) (some : 0 < k)
    (ok : u.Correct Good) (room : Plan.fits r u d) : k+1 ≤ d :=
  (Nat.pow_lt_pow_iff_right (a := r+1) (by omega)).mp (lower two some ok room)

set_option exponentiation.threshold 512 in
theorem thirty_one {u : Plan 31 (Local 62)} (ok : u.Correct Good) (room : Plan.fits 1 u d) :
    311 ≤ d := by
  have strict := lower (u := u) (by decide) (by decide) ok room
  change (2^5)^62 < 2^d at strict
  rw [← Nat.pow_mul] at strict
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp strict

abbrev Flag (r k : Nat) := Fin r → Local k → Bool

def raised (p : Flag r k) (j : Fin k) : Flag r k :=
  fun i input => p i input || input j == .need

def veto : List (Fin k) → Flag r k → Plan r (Local k)
  | [], p => .step (w := r) ⟨id, p⟩ (.leaf fun _ _ => true) (.leaf fun _ _ => false)
  | j::js, p =>
    .step (w := r) ⟨id, fun i input => p i input || input j == .supply⟩
      (veto js (raised p j)) (veto js p)

def clean (p : Flag r k) (x : Profile r k) := ¬∃ i, p i (x i)

def covered (x : Profile r k) (js : List (Fin k)) :=
  ∀ j ∈ js, (∃ i, x i j = .need) → ∃ i, x i j = .supply

theorem decision (js : List (Fin k)) (p : Flag r k) (x : Profile r k) (i : Fin r) :
    (veto js p).read x i = true ↔ clean p x ∧ covered x js := by
  induction js generalizing p
  · simp [veto, Plan.read, Poll.joined, Poll.active, clean, covered]
  rename_i j js ih
  rw [veto, Plan.read]
  simp only [Poll.joined, Poll.active, id_eq, Bool.or_eq_true, beq_iff_eq]
  split <;> rw [ih]
  all_goals simp [covered, clean, raised]
  all_goals grind

theorem rounds (js : List (Fin k)) (p : Flag r k) :
    Plan.fits r (veto js p) (js.length+1) := by
  induction js generalizing p
  · exact ⟨Nat.le_refl _, trivial, trivial⟩
  rename_i j js ih
  exact ⟨Nat.le_refl _, ih _, ih _⟩

theorem attained (r k : Nat) :
    ∃ u : Plan r (Local k), u.Correct Good ∧ Plan.fits r u (k+1) := by
  let p : Flag r k := fun _ _ => false
  refine ⟨veto (List.finRange k) p, ?_, ?_⟩
  · intro x i
    simp [decision, clean, p, Good, covered]
  simpa using rounds (List.finRange k) p

theorem optimal (r k : Nat) (two : 2 ≤ r) (some : 0 < k) :
    (∃ u : Plan r (Local k), u.Correct Good ∧ Plan.fits r u (k+1)) ∧
    ∀ u : Plan r (Local k), u.Correct Good → ∀ d, Plan.fits r u d → k+1 ≤ d :=
  ⟨attained _ _, fun _ ok _ room => wired two some ok room⟩

end Pinwheel.Collective.Compatibility
