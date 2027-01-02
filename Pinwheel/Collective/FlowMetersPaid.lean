import Pinwheel.Collective.FlowMetersNone

/-! The detector charge reveals the first contact time under continuous renewal. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j : Test ι α} {l : List (Test ι α)}


def Bills (g : List ι) (p : States ι) (l : List (Test ι α)) (w v : List Pair) :=
  ∀ i ∈ g, Cover.cost i (p i) (log l w) = Cover.cost i (p i) (log l v)

theorem bound {x : List (Cover.Frame ι)} :
    Cover.cost i s x ≤ x.length ∧ (off s → Cover.cost i s x = x.length) := by
  induction x generalizing s
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  rename_i a x ih
  rw [Cover.price,List.length_cons]
  have v := ih (s:=Cover.advance i s a)
  constructor
  · have e : (off (Cover.advance i s a)).toNat ≤ 1 := by cases off (Cover.advance i s a) <;> decide
    omega
  intro e
  have h : off (Cover.advance i s a) = true := by rw [Cover.advance_spent,e]; rfl
  rw [v.2 h,h]
  simp [Nat.add_comm]

theorem immediate (e : w.length = l.length) :
    off (change p j a i) = true ↔ Cover.cost i (p i) (log (j::l) (a::w)) = l.length+1 := by
  have k := bound (i:=i) (s:=change p j a i) (x:=log l w)
  have n : (log l w).length = l.length := by simp [log,e]
  rw [n] at k
  rw [records,Cover.price]
  change _ ↔ (off (change p j a i)).toNat + Cover.cost i (change p j a i) (log l w) = _
  cases t : off (change p j a i) <;> simp [t] at * <;> omega

theorem Bills.first (e : Bills g p (j::l) (a::w) (b::v))
    (r : w.length = l.length) (t : v.length = l.length) (m : i ∈ g) :
    off (change p j a i) = off (change p j b i) := by
  apply Bool.eq_iff_iff.mpr
  rw [immediate r,immediate t,e i m]

theorem Bills.tail (e : Bills g p (j::l) (a::w) (a::v)) :
    Bills g (change p j a) l w v := by
  intro i m
  have k := e i m
  rw [records,records,Cover.price,Cover.price] at k
  exact Nat.add_left_cancel k

end Pinwheel.Collective.Flow.Counters
