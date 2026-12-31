import Pinwheel.Collective.SelfClockMove

/-! Reduce paths and all repeated targets while paying each minimum exactly. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}
  {xs ys : List Nat} {f g : Nat → Nat}

structure Problem (K : Nat) (xs : List Nat) (f : Nat → Nat) : Prop where
  clean : xs.Nodup
  index : ∀ i ∈ xs, i < K
  target : ∀ i ∈ xs, 0 < f i ∧ f i < K

def scratch (xs : List Nat) := if 0 ∈ xs then 1 else 0

structure Solves (K : Nat) (xs : List Nat) (f : Nat → Nat) (w : List Frame) : Prop where
  budget : w.length + scratch xs ≤ 2 * xs.length
  active : ∀ i ∈ xs, Maps K w i (f i) (fee i (f i))
  keep : ∀ i, i < K → 0 < i → i ∉ xs → Maps K w i i 0

def Goal (K : Nat) (xs : List Nat) (f : Nat → Nat) := ∃ w, Solves K xs f w

def Smaller (K : Nat) (xs : List Nat) :=
  ∀ ys, ys.length < xs.length → ∀ g, Problem K ys g → Goal K ys g

theorem Problem.erase (p : Problem K xs f) (i : Nat) :
    Problem K (xs.erase i) f := by
  exact ⟨p.clean.erase i, fun x hx => p.index x (List.mem_of_mem_erase hx),
    fun x hx => p.target x (List.mem_of_mem_erase hx)⟩

theorem erase_cost (d : xs.Nodup) (hi : i ∈ xs)
    (t : w.length + scratch (xs.erase i) ≤ 2 * (xs.erase i).length) :
    (move i j ++ w).length + scratch xs ≤ 2 * xs.length := by
  have m := move_size i j
  have P := List.length_pos_of_mem hi
  rw [List.length_erase_of_mem hi] at t
  rw [List.length_append]
  by_cases e : i = 0
  · subst i
    simp [scratch,hi] at *
    omega
  · have h : scratch (xs.erase i) = scratch xs := by
      simp [scratch,d.mem_erase_iff,Ne.symm e]
    rw [h] at t
    omega

theorem peel (p : Problem K xs f) (ih : Smaller K xs)
    (hi : i ∈ xs) (hj : j < K) (cost : fee i j + fee j (f i) = fee i (f i))
    (resume : ∀ w, Solves K (xs.erase i) f w → Maps K w j (f i) (fee j (f i))) :
    Goal K xs f := by
  have h : (xs.erase i).length < xs.length := by
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  obtain ⟨w,s⟩ := ih _ h f (p.erase i)
  refine ⟨move i j ++ w, erase_cost p.clean hi s.budget, ?_, ?_⟩
  · intro k hk
    by_cases e : k = i
    · subst k
      rw [← cost]
      exact Maps.seq (move_price hj) (resume w s)
    · simpa using Maps.seq (move_other K j e) (s.active k (p.clean.mem_erase_iff.mpr ⟨e,hk⟩))
  · intro k hk hp hn
    have ne : k ≠ i := fun e => hn (e ▸ hi)
    exact Maps.seq (move_other K j ne) (s.keep k hk hp (fun h => hn (List.mem_of_mem_erase h)))

theorem leaf (p : Problem K xs f) (ih : Smaller K xs)
    (hi : i ∈ xs) (stop : f i = i ∨ f i ∉ xs) : Goal K xs f := by
  apply peel p ih hi (p.target i hi).2
  · simp [fee]
  · intro w s
    have fresh : f i ∉ xs.erase i := by
      rw [p.clean.mem_erase_iff]
      exact fun h => stop.elim h.1 (fun a => a h.2)
    simpa [fee] using s.keep (f i) (p.target i hi).2 (p.target i hi).1 fresh

theorem merge (p : Problem K xs f) (ih : Smaller K xs)
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) (same : f j = f i)
    (bill : fee i j + fee j (f i) = fee i (f i)) : Goal K xs f := by
  apply peel p ih hi (p.index j hj) bill
  intro w s
  rw [← same]
  exact s.active j (p.clean.mem_erase_iff.mpr ⟨Ne.symm ne,hj⟩)

theorem duplicate (p : Problem K xs f) (ih : Smaller K xs)
    (hi : i ∈ xs) (hj : j ∈ xs) (lt : i < j) (eq : f i = f j) : Goal K xs f := by
  by_cases h : i ≤ f i ∧ f i < j
  · apply merge p ih hj hi (Nat.ne_of_gt lt) eq
    simp [fee,← eq,Nat.not_lt.mpr h.1,lt,h.2]
  · apply merge p ih hi hj (Nat.ne_of_lt lt) eq.symm
    simp [fee,Nat.not_lt.mpr (Nat.le_of_lt lt)]
    split <;> split <;> omega

end Pinwheel.Collective.SelfClock
