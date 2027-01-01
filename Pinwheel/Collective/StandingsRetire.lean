import Pinwheel.Collective.StandingsWinner

/-! A removes every winner. Late losses return. Early losses stay gone. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}

def roundSlots (c : Field ι) (xs : List (Column ι)) := scan c xs ++ [retire c]

def out (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  next g (retire c) (result g c s xs).finish

def closing (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  vote g (retire c) (result g c s xs).finish

theorem finalA : (vote g (retire c) s).left = true ↔ Active g c s := by
  have a (i : ι) : offers (retire c) s i = .left ↔ c i = true ∧ Live s i := by
    unfold offers retire Duplex.state off Live
    cases s i <;> cases e : c i <;> simp [e]
  simp [vote,a,Active,Member,and_assoc]

theorem finalB : (vote g (retire c) s).right = false := by
  have a (i : ι) : offers (retire c) s i ≠ .right := by
    unfold offers retire Duplex.state off
    cases s i <;> cases e : c i <;> simp [e]
  simp [vote,a]

theorem report : (closing g c s xs).left = true ↔ Active g c s := by
  rw [closing,finalA]
  constructor
  · rintro ⟨i,hi,l⟩
    exact ⟨i,hi,((tied hi).mp l).1⟩
  · exact fun h => h.finish _

theorem transition (hi : Member g c i) :
    (Live (next g (retire c) s) i ↔ ¬Live s i ∧ ¬Early s i) ∧
    (Live (next g (retire c) s) i ∨ Early (next g (retire c) s) i) := by
  have a : Live s i → (vote g (retire c) s).left = true :=
    fun l => finalA.mpr ⟨i,hi,l⟩
  unfold Live Early next
  unfold Live at a
  have b := finalB (g:=g) (c:=c) (s:=s)
  cases h : s i <;> cases l : (vote g (retire c) s).left <;>
    simp only [Duplex.update,b,l,h] at a ⊢ <;> simp [retire,hi.2] at a ⊢

theorem boundary : Boundary g c (out g c s xs) := by
  exact fun i hi => (transition (s:=(result g c s xs).finish) hi).2

theorem nextRound (f : Boundary g c s) (hi : Member g c i) :
    Live (out g c s xs) i ↔ Live s i ∧ score xs i ≠ best g c s xs := by
  rw [out,(transition hi).1,tied hi,early]
  rcases f i hi with l|e
  · have a : ¬Early s i := by simp [Early,show s i = .live from l]
    simp [l,a]
  · have a : ¬Live s i := by rcases e with h|h <;> simp [Live,h]
    simp [e,a]

theorem playRound : (play g s (roundSlots c xs)).finish = out g c s xs ∧
    (play g s (roundSlots c xs)).words = (result g c s xs).words ++ [closing g c s xs] := by
  simp [roundSlots,Duplex.concat,Duplex.chain,play,result,out,closing]

theorem quietRound (hi : Member g c i) :
    cost g s (roundSlots c xs) i = cost g s (scan c xs) i := by
  simp [roundSlots,append,cost,quietAt,retire,hi.2]

end Pinwheel.Collective.Standings
