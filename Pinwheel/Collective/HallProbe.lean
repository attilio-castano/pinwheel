import Pinwheel.Collective.HallInterface

/-! The reverse equivalence is exact. A single earlier unit request
at the common deadline can test any visible comparison. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}

def insert (x : Allocation.Stream) (i : Nat) : Allocation.Stream := fun j => j = i ∨ x j

def probe {i n : Nat} (lt : i < n) : Job := ⟨i,n,1,Nat.le_of_lt lt⟩

def Unseen (upper : Bool) (n : Nat) (x : Allocation.Stream) (s t : Nat) :=
  ∀ y js mark tag r l, Prefix upper n y js x s mark r →
    Prefix upper n y js x t tag l → mark = tag

theorem probe.first (lt : i < n) (x : Allocation.Stream) :
    At (((probe lt).bid n).ask (insert x i)) 1 i := by
  refine ⟨⟨Or.inl rfl,Or.inr ⟨Nat.le_refl i,lt⟩⟩,?_⟩
  have e : hits (((probe lt).bid n).ask (insert x i)) i = hits (both x (fun _ => False)) i := by
    apply same
    intro j fit
    simp only [probe,Job.bid,Bid.ask,insert,both]
    grind
  rw [e,empty]

theorem probe.out (lt : i < n) (no : ¬x i) :
    ((probe lt).bid n).out (insert x i) = x := by
  have a := probe.first lt x
  funext k
  apply propext
  rw [Bid.out,remove,Bid.win,take]
  have test : hits (((probe lt).bid n).ask (insert x i)) k < ((probe lt).bid n).cap ↔ k ≤ i :=
    atRank_iff a
  rw [test]
  simp only [probe,Job.bid,Bid.ask,insert]
  grind

theorem probe.second (lt : i+1 < n) (on : x (i+1)) :
    At (((probe (show i < n by omega)).bid n).ask (insert x i)) 2 (i+1) := by
  refine ⟨⟨Or.inr on,Or.inr ⟨Nat.le_succ i,lt⟩⟩,?_⟩
  rw [(probe.first (show i < n by omega) x).complete]

theorem Visible.test (vis : Visible upper x i) (lt : i < n) :
    ∃ (y : Allocation.Stream) (u : Job), 0 < u.units ∧ u.stop = n ∧ (u.bid n).out y = x ∧
      At ((u.bid n).ask y) (rank upper u.units) i := by
  cases upper
  · exact ⟨_,probe lt,Nat.zero_lt_one,rfl,probe.out lt vis,probe.first lt _⟩
  obtain ⟨pos,no,on⟩ := vis
  cases i
  · omega
  rename_i i
  have prev : i < n := by omega
  exact ⟨_,probe prev,Nat.zero_lt_one,rfl,probe.out prev no,probe.second lt on⟩

theorem exactTests : Unseen upper n x s t ↔ Same upper n x s t := by
  refine ⟨?_,fun e _ _ _ _ _ _ a b => a.congr b e⟩
  intro indist i lt vis
  obtain ⟨y,u,pos,_,rfl,event⟩ := vis.test lt
  have e := indist _ _ _ _ _ _ (.step pos event (.nil _ s)) (.step pos event (.nil _ t))
  simpa using e

end Pinwheel.Collective.Hall
