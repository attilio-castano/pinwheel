import Pinwheel.Collective.StandingsDigit

/-! Right pulses report the next distinct key. All copies survive the comparisons. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}

def scan (c : Field ι) (xs : List (Column ι)) := xs.map (digit c)

def bits (xs : List (Column ι)) (i : ι) := xs.map fun q => q.high i

def result (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  play g s (scan c xs)

def answers (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  (result g c s xs).words.map Pair.right

def score (xs : List (Column ι)) (i : ι) := Radix.value (bits xs i)

def best (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  Radix.value (answers g c s xs)

open Radix (value fits exact_bits)

theorem head : answers g c s (p::xs) =
    top g c s p :: answers g c (next g (digit c p) s) xs := by
  rfl

theorem size : (answers g c s xs).length = xs.length := by
  induction xs generalizing s
  · rfl
  · simp [head, *]

theorem tie (hi : Member g c i) :
    Live (result g c s xs).finish i ↔ Live s i ∧ bits xs i = answers g c s xs := by
  induction xs generalizing s
  · simp [result,play,scan,bits,answers]
  rename_i p xs ih
  change Live (result g c (next g (digit c p) s) xs).finish i ↔ _
  rw [ih,keep hi,head]
  simp [bits,and_assoc]

theorem tied (hi : Member g c i) :
    Live (result g c s xs).finish i ↔ Live s i ∧ score xs i = best g c s xs := by
  unfold score best
  rw [tie hi,exact_bits (by simp [bits,size])]

theorem early : Early (result g c s xs).finish i ↔ Early s i := by
  induction xs generalizing s
  · rfl
  rename_i p xs ih
  change Early (result g c (next g (digit c p) s) xs).finish i ↔ _
  rw [ih,fixed]

theorem Active.finish (h : Active g c s) (xs : List (Column ι)) :
    Active g c (result g c s xs).finish := by
  induction xs generalizing s
  · exact h
  · rename_i p xs ih
    exact ih (h.step p)

theorem attained (h : Active g c s) (xs : List (Column ι)) :
    ∃ i, Member g c i ∧ Live s i ∧ score xs i = best g c s xs := by
  obtain ⟨i,hi,l⟩ := h.finish xs
  exact ⟨i,hi,(tied hi).mp l⟩

theorem upper (hi : Member g c i) (live : Live s i) : score xs i ≤ best g c s xs := by
  induction xs generalizing s
  · exact Nat.le_refl _
  rename_i p xs ih
  unfold score best
  rw [head]
  change value (p.high i :: bits xs i) ≤ _
  rw [value,value,size]
  have len : (bits xs i).length = xs.length := by simp [bits]
  rw [len]
  by_cases e : p.high i = top g c s p
  · rw [e]
    exact Nat.add_le_add_left (ih ((keep hi).mpr ⟨live,e⟩)) _
  · have first := head_le (p:=p) hi live
    have hu := fits (bits xs i)
    rw [len] at hu
    cases x : p.high i <;> cases y : top g c s p <;> simp [x,y] at e first ⊢ <;> omega

theorem emptyWin (h : ¬Active g c s) : best g c s xs = 0 := by
  induction xs generalizing s
  · rfl
  rename_i p xs ih
  have zero : top g c s p = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨i,hi,l,_⟩ := present.mp e
    exact h ⟨i,hi,l⟩
  have rest : ¬Active g c (next g (digit c p) s) := by
    rintro ⟨i,hi,l⟩
    exact h ⟨i,hi,((keep hi).mp l).1⟩
  simpa [best,head,zero,value] using ih rest

end Pinwheel.Collective.Standings
