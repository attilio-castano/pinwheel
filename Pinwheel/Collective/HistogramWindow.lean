import Pinwheel.Collective.HistogramPulse

/-! Two offset release intervals. Their exclusive parts are
single pulses even when different members launch a tick late. -/
namespace Pinwheel.Collective.Histogram

open Cycle

abbrev Slot := Bool × Bool

/-- Earliest and latest offer among members of each pool. -/
structure Skew where
  a₀ : Nat
  a₁ : Nat
  b₀ : Nat
  b₁ : Nat
  left : a₀ ≤ a₁
  right : b₀ ≤ b₁
  a : a₁ ≤ 1
  b : b₁ ≤ 1

def period (n : Nat) := 8*n-3
def fallA (n : Nat) (s : Skew) := 4*n+2+s.a₀
def riseB (n : Nat) (s : Skew) := 4*n-2+s.b₁
def fallB (n : Nat) (s : Skew) := 8*n-4+s.b₀

def wireA (n : Nat) (s : Skew) (x : Slot) (i : Nat) :=
  x.1 && decide (s.a₁ ≤ i ∧ i < fallA n s)

def wireB (n : Nat) (s : Skew) (x : Slot) (i : Nat) :=
  x.2 && decide (riseB n s ≤ i ∧ i < fallB n s)

def cTrace (n : Nat) (s : Skew) (x : Slot) :=
  if x.1 then pulse (period n) s.a₁ (if x.2 then riseB n s else fallA n s)
  else off (period n)

def eTrace (n : Nat) (s : Skew) (x : Slot) :=
  if x.2 then pulse (period n) (if x.1 then fallA n s else riseB n s) (fallB n s)
  else off (period n)

variable {n q i : Nat} {s : Skew} {x : Slot} {xs : List Slot}

theorem active {l r t : Nat} (a : l ≤ r) (b : r ≤ t) (inside : i < t) :
    (pulse t l r)[i]? = some (decide (l ≤ i ∧ i < r)) := by
  simp only [pulse,on,off,List.getElem?_append,List.getElem?_replicate,
    List.length_append,List.length_replicate]
  by_cases p : i < l
  · simp [p,show i < l+(r-l) by omega,show ¬ l ≤ i by omega]
  by_cases q : i < r
  · simp [show i < l+(r-l) by omega,p,show i-l < r-l by omega,show l ≤ i by omega,q]
  simp [show ¬ i < l+(r-l) by omega,show i-(l+(r-l)) < t-r by omega,q]

theorem order (h : 2 ≤ n) (s : Skew) :
    s.a₁ ≤ riseB n s ∧ riseB n s ≤ fallA n s ∧ fallA n s ≤ fallB n s ∧
      fallB n s ≤ period n := by
  have := s.left
  have := s.right
  have := s.a
  have := s.b
  unfold riseB fallA fallB period
  omega

theorem cWire (h : 2 ≤ n) (s : Skew) (x : Slot) (hi : i < period n) :
    (cTrace n s x)[i]? = some (wireA n s x i && !wireB n s x i) := by
  obtain ⟨a,b,c,d⟩ := order h s
  unfold cTrace
  split
  · rw [active (by split <;> omega) (by split <;> omega) hi]
    rename_i yes
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    cases other : x.2 <;> simp [wireA,wireB,yes,other] <;> omega
  rename_i no
  simp [off,hi,wireA,no]

theorem eWire (h : 2 ≤ n) (s : Skew) (x : Slot) (hi : i < period n) :
    (eTrace n s x)[i]? = some (wireB n s x i && !wireA n s x i) := by
  obtain ⟨a,b,c,d⟩ := order h s
  unfold eTrace
  split
  · rw [active (by split <;> omega) d hi]
    rename_i yes
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    cases other : x.1 <;> simp [wireA,wireB,yes,other] <;> omega
  rename_i no
  simp [off,hi,wireB,no]

theorem cLong (h : 2 ≤ n) (s : Skew) (x : Slot) : (cTrace n s x).length = period n := by
  obtain ⟨a,b,c,d⟩ := order h s
  unfold cTrace
  split
  · exact duration (by split <;> omega) (by split <;> omega)
  simp [off]

theorem eLong (h : 2 ≤ n) (s : Skew) (x : Slot) : (eTrace n s x).length = period n := by
  obtain ⟨a,b,c,d⟩ := order h s
  unfold eTrace
  split
  · exact duration (by split <;> omega) d
  simp [off]

theorem cPaid (h : 2 ≤ n) (s : Skew) (x : Slot) :
    hits 4 0 (cTrace n s x) = (if x.1 then if x.2 then n else n+1 else 0) ∧
    act 4 (cTrace n s x) 0 = 0 := by
  have aa := s.a
  have bb := s.b
  have lo := s.left
  unfold cTrace
  by_cases a : x.1 = true
  · rw [if_pos a,if_pos a]
    cases x.2
    · simp only [Bool.false_eq_true,↓reduceIte]
      have eq := paid (q := 0) (l := s.a₁) (r := fallA n s) (t := period n)
        (k := n+1) (by omega) (by unfold fallA; omega) (by unfold fallA period; omega)
        (by unfold fallA; omega) (by unfold fallA; omega)
      exact ⟨eq.1,eq.2.trans (by unfold period; omega)⟩
    have eq := paid (q := 0) (l := s.a₁) (r := riseB n s) (t := period n)
      (k := n) (by omega) (by unfold riseB; omega) (by unfold riseB period; omega)
      (by unfold riseB; omega) (by unfold riseB; omega)
    exact ⟨eq.1,eq.2.trans (by unfold period; omega)⟩
  simp [a]

theorem ePaid (h : 2 ≤ n) (s : Skew) (x : Slot) (small : q ≤ 2) :
    hits 4 q (eTrace n s x) = (if x.2 then if x.1 then n-1 else n else 0) ∧
    act 4 (eTrace n s x) q ≤ 2 := by
  have aa := s.a
  have bb := s.b
  have lo := s.left
  have hi := s.right
  unfold eTrace
  by_cases b : x.2 = true
  · rw [if_pos b,if_pos b]
    cases x.1 <;> simp only [Bool.false_eq_true,↓reduceIte]
    · have eq := paid (q := q) (l := riseB n s) (r := fallB n s) (t := period n) (k := n)
        (by unfold riseB; omega) (by unfold riseB fallB; omega)
        (by unfold fallB period; omega) (by unfold riseB fallB; omega) (by unfold riseB fallB; omega)
      refine ⟨eq.1,?_⟩
      rw [eq.2]
      unfold riseB period
      omega
    have eq := paid (q := q) (l := fallA n s) (r := fallB n s) (t := period n) (k := n-1)
      (by unfold fallA; omega) (by unfold fallA fallB; omega)
      (by unfold fallB period; omega) (by unfold fallA fallB; omega) (by unfold fallA fallB; omega)
    refine ⟨eq.1,?_⟩
    rw [eq.2]
    unfold fallA period
    omega
  simp [b]
  omega

end Pinwheel.Collective.Histogram
