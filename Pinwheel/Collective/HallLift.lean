import Pinwheel.Collective.HallBound

/-! Lift a witness from a suffix. Include a short requester or any
requester who used a slot wanted by a member of the witness. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}

def Include (n : Nat) (b : Bid) (x p : Allocation.Stream) :=
  hits (b.win x) n < b.cap ∨ ∃ j, j < n ∧ b.win x j ∧ p j

theorem skipEarlier (hit : b.win x j) (on : b.ask x k) (off : ¬ b.win x k) : j < k := by
  have lt := hit.2
  apply Nat.lt_of_not_ge
  intro le
  exact off ⟨on,Nat.lt_of_le_of_lt (more _ le) lt⟩

theorem Include.covers (pick : Include n b x p) (order : Gamma n b.wants p)
    (le : k < n) (live : b.out x k) (ask : b.wants k) : p k := by
  have yes : b.ask x k := ⟨live.1,ask⟩
  rcases pick with short|⟨j,_,win,on⟩
  · have used := more (b.ask x) (Nat.le_of_lt le)
    rw [Bid.win,taken] at short
    exact False.elim (live.2 ⟨yes,by omega⟩)
  exact order j k (skipEarlier win yes live.2) le win.1.2 ask on

theorem Include.add (pick : Include n b x p) (order : Gamma n b.wants p) :
    hits (both x (either b.wants p)) n =
      hits (b.win x) n + hits (both (b.out x) p) n := by
  have sub (i) (_ : i < n) (on : b.win x i) : both x (either b.wants p) i :=
    ⟨on.1.1,Or.inl on.1.2⟩
  rw [← split sub]
  apply congrArg (hits (b.win x) n + ·)
  apply same
  intro k le
  exact ⟨fun h => ⟨h.1,h.2.elim (pick.covers order le h.1) id⟩,fun h => ⟨h.1,Or.inr h.2⟩⟩

theorem skip (pass : ¬ Include n b x p) :
    short b x n = 0 ∧ hits (both x p) n = hits (both (b.out x) p) n := by
  constructor
  · exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun h => pass (Or.inl h))
  apply same
  intro j lt
  exact ⟨fun h => ⟨⟨h.1,fun win => pass (Or.inr ⟨j,lt,win,h.2⟩)⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

end Pinwheel.Collective.Hall
