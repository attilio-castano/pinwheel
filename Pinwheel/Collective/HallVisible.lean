import Pinwheel.Collective.HallReturn

/-! Two return comparisons are observable at a cut. The final award
falls on a closed slot. The first refusal falls on a reopening. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}

def Visible (upper : Bool) (x : Allocation.Stream) (i : Nat) :=
  if upper then 0 < i ∧ ¬ x (i-1) ∧ x i else ¬ x i

def Same (upper : Bool) (n : Nat) (x : Allocation.Stream) (s t : Nat) :=
  ∀ i, i < n → Visible upper x i → (n-i ≤ s ↔ n-i ≤ t)

theorem earlier (event : At (b.ask x) (b.cap+1) j)
    (lt : i < j) (live : b.ask x i) : b.win x i := by
  have le := more (b.ask x) (show i+1 ≤ j from lt)
  rw [hits,Pooling.bit,if_pos live] at le
  have := event.2
  exact ⟨live,by omega⟩

theorem denied (event : At (b.ask x) (b.cap+1) j) : b.out x j := by
  refine ⟨event.1.1,fun win => ?_⟩
  have := win.2
  have := event.2
  omega

theorem reopened (pos : 0 < u.units)
    (event : At ((u.bid n).ask x) ((u.bid n).cap+1) j) (lt : j < n) :
    Visible true ((u.bid n).out x) j := by
  have e : hits ((u.bid n).ask x) j = u.units := Nat.succ.inj event.2
  obtain ⟨i,ij,on⟩ := reach pos (Nat.le_of_eq e.symm)
  refine ⟨by omega,?_,denied event⟩
  intro live
  apply live.2
  refine earlier event (by omega) ⟨live.1,?_⟩
  have hi := event.1.2
  have lo := on.1.2
  simp only [Job.bid] at hi lo ⊢
  omega

theorem visible (pos : 0 < u.units)
    (event : At ((u.bid n).ask x) (rank upper u.units) j) (lt : j < n) :
    Visible upper ((u.bid n).out x) j := by
  cases upper
  · have win : (u.bid n).win x j := ⟨event.1,(atRank_iff event).mpr (Nat.le_refl j)⟩
    exact fun live => live.2 win
  exact reopened pos event lt

theorem Same.answer (pos : 0 < u.units)
    (event : At ((u.bid n).ask x) (rank upper u.units) j)
    (eq : Same upper n ((u.bid n).out x) s t) : n-j ≤ s ↔ n-j ≤ t := by
  by_cases lt : j < n
  · exact eq j lt (visible pos event lt)
  omega

theorem beyond (event : At ((u.bid n).ask x) (rank upper u.units) j)
    (obs : Visible upper x i) (off : ¬Visible upper ((u.bid n).out x) i) :
    u.start ≤ i ∧ i < j ∨ n ≤ i := by
  cases upper
  · exact False.elim (off fun live => obs live.1)
  obtain ⟨a,b,c⟩ := obs
  have win : (u.bid n).win x i := by
    apply byContradiction
    intro no
    exact off ⟨a,fun h => b h.1,c,no⟩
  have lt := skipEarlier win event.1 (denied event).2
  have fit := win.1.2
  simp only [Job.bid] at fit
  omega

theorem Same.pull (pos : 0 < u.units)
    (event : At ((u.bid n).ask x) (rank upper u.units) j)
    (eq : Same upper n ((u.bid n).out x) s t) :
    Same upper n x (hold (n-j) (n-u.start) s) (hold (n-j) (n-u.start) t) := by
  intro i lt obs
  have ans := eq.answer pos event
  unfold hold
  by_cases test : Visible upper ((u.bid n).out x) i
  · have := eq i lt test
    split <;> split <;> omega
  have := beyond event obs test
  split <;> split <;> omega

end Pinwheel.Collective.Hall
