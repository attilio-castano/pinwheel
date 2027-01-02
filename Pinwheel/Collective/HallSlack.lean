import Pinwheel.Collective.HallInterval

/-! Characterize when adding or skipping one requester preserves tightness.
The two tests can be different even when the suffix is fixed. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}

def Can (n : Nat) (b : Bid) (x p : Allocation.Stream) :=
  ∀ j, j < n → b.out x j → b.wants j → p j

def Tight (n : Nat) (x : Allocation.Stream) (bs : List Bid) (p : Allocation.Stream) (w : Nat) :=
  w = loss n x bs + hits (both x p) n

theorem reflect (sub : ∀ i, i < n → x i → y i) (le : hits y n ≤ hits x n)
    (lt : j < n) (yes : y j) : x j := by
  induction n
  · omega
  rename_i n ih
  have prior := mono (x := x) (y := y) (n := n) (fun i lt => sub i (by omega))
  have last := sub n (by omega)
  rw [hits,hits,Pooling.bit,Pooling.bit] at le
  by_cases h : j < n
  · exact ih (fun _ fit => sub _ (by omega)) (by grind) h
  have e : j = n := by omega
  subst j
  grind

theorem lose (cut : Cut bs p w) (n : Nat) (x : Allocation.Stream) :
    w ≤ loss n x bs + hits (both x p) n := by
  have a := cut.bound (allocation n x bs)
  have := paid n x bs
  omega

theorem avoid (cut : Cut bs p w) :
    Tight n x (b::bs) p w ↔ Tight n (b.out x) bs p w ∧ ¬Include n b x p := by
  constructor
  have wk := lose cut n (b.out x)
  have sub : ∀ i, i < n → both (b.out x) p i → both x p i := fun _ _ h => ⟨h.1.1,h.2⟩
  have le := mono sub
  simp only [Tight,loss,short]
  intro e
  refine ⟨by omega,?_⟩
  rintro (lt|⟨j,lt,win,on⟩)
  · omega
  exact (reflect sub (by omega) lt ⟨win.1.1,on⟩).1.2 win
  rintro ⟨eq,no⟩
  rw [Tight,loss,(skip no).1,(skip no).2,Nat.zero_add]
  exact eq

theorem select (cut : Cut bs p w) :
    Tight n x (b::bs) (either b.wants p) (b.cap+w) ↔
      Tight n (b.out x) bs p w ∧ Can n b x p := by
  have sub (i) (_ : i < n) (on : b.win x i) : both x (either b.wants p) i :=
    ⟨on.1.1,Or.inl on.1.2⟩
  have wk := lose cut n (b.out x)
  have bound := (stable b x n).quota
  rw [clipped _ (Nat.le_refl _)] at bound
  have more : ∀ i, i < n → both (b.out x) p i → both (b.out x) (either b.wants p) i :=
    fun _ _ h => ⟨h.1,Or.inr h.2⟩
  have le := mono more
  rw [Tight,Tight,loss,short,← split sub]
  change b.cap + w = _ + (hits (b.win x) n + hits (both (b.out x) (either b.wants p)) n) ↔ _
  constructor
  intro eq
  refine ⟨by omega,?_⟩
  intro j lt live on
  exact (reflect more (by omega) lt ⟨live,Or.inl on⟩).2
  rintro ⟨tight,can⟩
  have hi : hits (both (b.out x) (either b.wants p)) n ≤ hits (both (b.out x) p) n :=
    mono (fun _ lt h => ⟨h.1,h.2.elim (can _ lt h.1) id⟩)
  omega

end Pinwheel.Collective.Hall
