import Lean
import Pinwheel.Collective.CoverageSearch

/-! Trust only the row checks. The proposed tables are closed
numerals built at elaboration time. -/
namespace Pinwheel.Collective.Feedback.Density

elab "coverage_table% " k:num : term => do
  let p := match k.getNat with
    | 0 => Mode.loose
    | 1 => Mode.priced
    | _ => Mode.fixed
  let b := generate p
  return Lean.mkApp2 (Lean.mkConst ``Book.mk)
    (Lean.mkRawNatLit b.size) (Lean.mkRawNatLit b.data)

def Portion (b : Book) (p : Mode) (base count : Nat) :=
  ∀ t : Fin count, base+t.val < b.size →
    Row.CanStop p (b.row (base+t.val)) ∧
      ∀ a : Fin 3, Checks b p (b.row (base+t.val)) (Cell.ofId a)

variable {b : Book} {p : Mode} {base n : Nat}

private theorem double (l : Portion b p base n) (r : Portion b p (base+n) n) :
    Portion b p base (n*2) := by
  intro t h
  by_cases small : t.val < n
  · exact l ⟨_,small⟩ h
  have eq : base+t.val = base+n+(t.val-n) := by omega
  rw [eq] at h ⊢
  exact r ⟨t.val-n,by omega⟩ h

private theorem whole (n : Nat) (le : b.size ≤ n) (c : Portion b p 0 n) :
    Valid b p := by
  intro i
  have k : i.val < n := by omega
  simpa using c ⟨i.val,k⟩ (by simp)

set_option maxHeartbeats 20000000 in
def looseTable : Book := coverage_table% 0

theorem looseSize : looseTable.size = 1664 := rfl

set_option maxRecDepth 50000 in
theorem looseRoots : Roots looseTable .loose := by
  unfold Roots
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem looseRows : Valid looseTable .loose := by
  apply whole (26*2*2*2*2*2*2) (by decide +kernel)
  iterate 6 all_goals apply double
  all_goals
    as_aux_lemma =>
      unfold Portion
      decide +kernel

set_option maxHeartbeats 20000000 in
def pricedTable : Book := coverage_table% 1

theorem pricedSize : pricedTable.size = 1764 := rfl

set_option maxRecDepth 50000 in
theorem pricedRoots : Roots pricedTable .priced := by
  unfold Roots
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem pricedRows : Valid pricedTable .priced := by
  apply whole (28*2*2*2*2*2*2) (by decide +kernel)
  iterate 6 all_goals apply double
  all_goals
    as_aux_lemma =>
      unfold Portion
      decide +kernel

set_option maxHeartbeats 20000000 in
def fixedTable : Book := coverage_table% 2

theorem fixedSize : fixedTable.size = 4847 := rfl

set_option maxRecDepth 50000 in
theorem fixedRoots : Roots fixedTable .fixed := by
  unfold Roots
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem fixedRows : Valid fixedTable .fixed := by
  apply whole (19*2*2*2*2*2*2*2*2) (by decide +kernel)
  iterate 8 all_goals apply double
  all_goals
    as_aux_lemma =>
      unfold Portion
      decide +kernel

theorem limits (p : Mode) {i j : Nat} {w : List Cell}
    (si : i < 36) (sj : j < 36) (ok : Claims p i j w) :
    3*w.count .ask ≤ cost p * w.length + credit p + bonus p (initial p - w.count .ask) := by
  cases p
  · exact bound looseRoots looseRows si sj ok
  · exact bound pricedRoots pricedRows si sj ok
  exact bound fixedRoots fixedRows si sj ok

end Pinwheel.Collective.Feedback.Density
