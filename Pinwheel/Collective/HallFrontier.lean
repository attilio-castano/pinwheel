import Pinwheel.Collective.HallSupply

/-! At a row, the suffix union need only be known on this row's
window. Earlier positions are tested against a single reversed frontier. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}

def Frontier (n : Nat) (x p : Allocation.Stream) (s : Nat) :=
  ∀ j, j < n → x j → (p j ↔ n-j ≤ s)

def rank (upper : Bool) (c : Nat) := if upper then c+1 else c

theorem atRank_iff {f : Allocation.Stream} (a : At f c j) :
    hits f k < c ↔ k ≤ j := by
  constructor
  · intro lt
    apply byContradiction
    intro bad
    have := more f (show j+1 ≤ k by omega)
    rw [a.complete] at this
    omega
  intro le
  have := more f le
  have := a.2
  omega

theorem Frontier.forced (atRank : At (b.ask x) b.cap j) (v : Frontier n b.wants p s) :
    Include n b x p ↔ n-j ≤ s := by
  have last : b.win x j := ⟨atRank.1,(atRank_iff atRank).mpr (Nat.le_refl j)⟩
  by_cases lt : j < n
  · constructor
    · rintro (short|⟨i,le,win,on⟩)
      · have paid := (Found.paid ⟨lt,atRank⟩)
        rw [Bid.win,taken] at short
        omega
      have := (atRank_iff atRank).mp win.2
      have := (v i le win.1.2).mp on
      omega
    exact fun h => Or.inr ⟨j,lt,last,(v j lt atRank.1.2).mpr h⟩
  have less := (atRank_iff atRank).mpr (show n ≤ j by omega)
  have owed : hits (b.win x) n < b.cap := by rw [Bid.win,taken]; omega
  exact iff_of_true (Or.inl owed) (by omega)

theorem Frontier.allowed (atRank : At (b.ask x) (b.cap+1) j) (v : Frontier n b.wants p s) :
    Can n b x p ↔ n-j ≤ s := by
  constructor
  · intro can
    by_cases lt : j < n
    · have no : ¬ b.win x j := fun win => by have := win.2; have := atRank.2; omega
      exact (v j lt atRank.1.2).mp (can j lt ⟨atRank.1.1,no⟩ atRank.1.2)
    omega
  intro le k fit live ask
  apply (v k fit ask).mpr
  have on : b.ask x k := ⟨live.1,ask⟩
  have hi : ¬ hits (b.ask x) k < b.cap := fun yes => live.2 ⟨on,yes⟩
  have step : ¬ k+1 ≤ j := by
    intro before
    have := (atRank_iff atRank).mpr before
    rw [hits,Pooling.bit,if_pos on] at this
    omega
  omega

theorem Frontier.pick (event : At (b.ask x) (rank upper b.cap) j)
    (v : Frontier n b.wants p s) : Pick upper n b x p ↔ n-j ≤ s := by
  cases upper
  · exact v.forced event
  exact v.allowed event

end Pinwheel.Collective.Hall
