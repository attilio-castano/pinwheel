import Pinwheel.Collective.FlowDecode

/-! The enabled row selects the relevant bits, which survive releasing all A
holds. The answers passed to the next stage are the remaining column sites. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}
  {j : Site I J} {i : I ⊕ J} {r : I → Bool} {c : J → Bool}

def result (g : List (Site I J)) (is : List I) (bits : List (I ⊕ J))
    (rs : List (I → Bool)) (f : Bits I J → Bits I J) (x : Bits I J) :=
  finish g (decoded g bits x) (lookup is rs f)

def prepared (g : List (Site I J)) (is : List I) (bits : List (I ⊕ J))
    (rs : List (I → Bool)) (f : Bits I J → Bits I J) (x : Bits I J) :=
  step g (rest wipe) (result g is bits rs f x)

omit [DecidableEq I] [DecidableEq J] in
theorem address_eq (h : Covers is) {q : I → Bool} :
    is.all (fun i => r i == q i) = true ↔ r = q := by
  simp only [List.all_eq_true,beq_iff_eq]
  exact ⟨fun e => funext (fun i => e i (h i)),fun e i _ => congrFun e i⟩

theorem access (h : Covers g) (k : Covers bits) (a : Covers is) :
    reaches (decoded g bits x) (entries is f) (.cell i c) ↔
    f (Sum.elim (fun j => x (.inl j)) c) i = true := by
  constructor
  · rintro ⟨p,z,t,w,u⟩
    cases z <;> simp only [entries] at w <;> try contradiction
    rw [(address_eq a).mp w,(chosen_row h k).mp t] at u
    exact u
  intro e
  let q : I → Bool := fun j => x (.inl j)
  exact ⟨q,.row q,(chosen_row h k).mpr rfl,(address_eq a).mpr rfl,e⟩

theorem result_cell (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    result g is bits rs f x (.cell i c) = .ready ↔ c = (fun j => x (.inr j)) ∧ f x i = false := by
  rw [result,lookup,changed_iff h b apart_entries,chosen_column h k,access h k a]
  apply and_congr_right
  rintro rfl
  have y : Sum.elim (fun j => x (.inl j)) (fun j => x (.inr j)) = x := by
    funext j; cases j <;> rfl
  rw [y,Bool.not_eq_true]

omit [DecidableEq I] [DecidableEq J] in
theorem stays (s : Hold) (y : Bool) : effect true s y = .early ↔ s = .early := by
  cases s <;> cases y <;> decide +kernel

theorem ready_data : prepared g is bits rs f x (.bit i) = .ready := by
  rw [prepared,step_wipe,result,lookup,matrix apart_entries.independent,untouched]
  have y : hit g (decoded g bits x) (rs.map (entries is f)) (.bit i) = false := by
    simp [hit,entries]
  simp [y,effect,stored]
  split <;> simp

theorem prepared_cell (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    prepared g is bits rs f x (.cell i c) = .ready ↔ c = (fun j => x (.inr j)) ∧ f x i = false := by
  rw [prepared,step_wipe,←result_cell h k a b]
  have e : result g is bits rs f x (.cell i c) ≠ .early := by
    rw [result,lookup,matrix apart_entries.independent,decoded,decode,finish_append,
      matrix (apart_test false).independent,matrix (apart_test true).independent]
    simp [stays,stored]
  cases q : result g is bits rs f x (.cell i c) <;> simp_all

theorem clean : prepared g is bits rs f x j ≠ .early := by
  rw [prepared,step_wipe]
  split <;> decide

end Pinwheel.Collective.Flow
