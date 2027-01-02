import Pinwheel.Collective.FlowQuietBaseline
import Pinwheel.Collective.FlowQuietParity

/-! No later request can influence an earlier decision. Removing
a suffix therefore clips the vacancy address even with feedback,
request preconditions and four-clock blocker delays. -/
namespace Pinwheel.Collective.Flow.Quiet

open Admit Return Line

namespace Prefix

variable {e : Graph} (r : Route e) {j m : Nat} (a k : Nat)

theorem sameRequest (lt : j < k) (small : j < 6) :
    r.allow (a % 2^k).testBit j = r.allow a.testBit j := by
  have old (i : Nat) (h : i < 6) (yes : r.reads j i) : i < k := by
    have link := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp yes).1).2
    have t := short r small
    exact Nat.lt_trans (Nat.lt_of_lt_of_le (r.hit _ t.1 i h link).1 t.2) lt
  unfold Route.allow
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]
  congr 3
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,Nat.testBit_mod_two_pow]
  apply exists_congr
  intro i
  by_cases h : i < 6 ∧ r.reads j i
  · simp [old i h.1 h.2]
  grind

theorem sameGrants (le : m ≤ k) (size : m ≤ 6) :
    greedy r.edge (r.allow (a % 2^k).testBit) m = greedy r.edge (r.allow a.testBit) m := by
  induction m
  · rfl
  rename_i m ih
  rw [greedy,greedy,ih (by omega) (by omega)]
  simp only [admit,sameRequest r a k (show m < k by omega) (show m < 6 by omega)]

theorem before (lt : j < k) (small : j < 6) :
    j ∈ grants r (a % 2^k).testBit ↔ j ∈ grants r a.testBit := by
  unfold grants
  rw [Admit.old (Nat.lt_succ_self j) small,sameGrants _ _ _ lt small,
    ← Admit.old (Nat.lt_succ_self j) small]

theorem off : k ∉ grants r (a % 2^k).testBit := by
  intro h
  have req := ((rule r _ k).mp h).2.1
  simp [Route.allow,Nat.testBit_mod_two_pow] at req

def trim (x : Nat × Nat) (n : Nat) := (x.1 % 2^n,x.2 % 2^n)

def result (p : Join) (x : Nat × Nat) := p.firstJob x.1 x.2

theorem clip (p : Join) : Truncates 6 trim (result p) := by
  rintro ⟨x,y⟩
  have found := p.found (a:=x) (b:=y)
  refine ⟨found.1,?_⟩
  intro b
  let test := p.vacant (x%2^b) (y%2^b)
  have early (i : Nat) (lt : i < b) (small : i < 6) : test i ↔ p.vacant x y i := by
    exact and_congr (not_congr (before p.left x b lt small)) (not_congr (before p.right y b lt small))
  apply (p.found (a:=x%2^b) (b:=y%2^b)).2.unique
  change Least test (min (p.firstJob x y) b)
  constructor
  · by_cases s : b ≤ p.firstJob x y
    · rw [Nat.min_eq_right s]
      exact ⟨off p.left _ _,off p.right _ _⟩
    rw [Nat.min_eq_left (by omega)]
    have size := found.1
    by_cases end0 : p.firstJob x y = 6
    · rw [end0]
      exact ⟨fun h => Nat.lt_irrefl _ ((rule _ _ 6).mp h).1,
      fun h => Nat.lt_irrefl _ ((rule _ _ 6).mp h).1⟩
    exact (early _ (by omega) (by omega)).mpr found.2.1
  intro i lt h
  have size := found.1
  exact found.2.2 i (by omega) ((early i (by omega) (by omega)).mp h)

theorem discriminate (p q : Join) :
    (∀ x, parity (result p x) = parity (result q x)) ↔ result p = result q := by
  exact full (clip p) (clip q) alternate

def alternating := [0,2,0,2,0,2,0]

def observe (p : Join) (x : Nat × Nat) := p.answer x.1 x.2 alternating 2

theorem oneBit (p : Join) (x : Nat × Nat) : observe p x = parity (result p x) := by
  have table : ∀ j : Fin 7, Nat.testBit 2 (Search.bookAt alternating j) = parity j := by
    decide +kernel
  exact table ⟨_,Nat.lt_succ_of_le (p.found (a:=x.1) (b:=x.2)).1⟩

theorem informative (p q : Join) : observe p = observe q ↔ result p = result q := by
  rw [funext_iff,← discriminate]
  simp only [oneBit]

theorem crews (p q : Join) :
    (∀ x : Nat × Nat, p.assigned x.1 x.2 Edit.rows = q.assigned x.1 x.2 Edit.rows) ↔
    result p = result q := by
  apply full (clip p) (clip q) (c:=Search.bookAt Edit.rows)
  have h : ∀ j : Fin 6, Search.bookAt Edit.rows j ≠ Search.bookAt Edit.rows (j.val+1) := by
    decide +kernel
  exact fun i b => h ⟨i,b⟩

open Machine

def load (d : Setup) (x : Nat × Nat) : Setup :=
  {d with a := x.1, b := x.2, book := alternating, mask := 2}

theorem inspect (d : Setup) (l : Board) (x : Nat × Nat) {s : History}
    (run : RunToService (load d x) l (once (load d x)) s) :
    (s 580 .rx).rx.Contents [Comparison.bit (parity (result (route d l) x))] := by
  rw [← oneBit]
  exact run.export.1

end Prefix

end Pinwheel.Collective.Flow.Quiet
