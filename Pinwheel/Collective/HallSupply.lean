import Pinwheel.Collective.HallSensitivity

/-! Changing availability of one real slot. The two unions of
interest sets give the effect of all separate one-slot changes. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {cs : List Bid}

structure Offer (n i : Nat) (x y : Allocation.Stream) : Prop where
  slot : i < n
  closed : ¬ x i
  opened : y i
  other : ∀ j, j ≠ i → (x j ↔ y j)

def Saved (p : Allocation.Stream) (i w v : Nat) :=
  (p i ∧ w = v+1) ∨ (¬p i ∧ w = v)

theorem Offer.update (a : Offer n i x y) (p : Allocation.Stream) :
    hits (both y p) n = hits (both x p) n + Pooling.bit (p i) := by
  obtain ⟨le,off,on,eq⟩ := a
  induction le
  · have prior : hits (both y p) i = hits (both x p) i :=
      same (fun j lt => and_congr_left' (eq j (Nat.ne_of_lt lt)).symm)
    rw [hits,hits,prior]
    simp [both,Pooling.bit,off,on]
  rename_i j le ih
  rw [hits,hits,ih]
  have same : both y p j ↔ both x p j := and_congr_left' (eq j (Nat.ne_of_gt le)).symm
  rw [propext same]
  omega

theorem Sweep.offer (s : Sweep false n x bs mark p w)
    (o : Ordered n bs) (a : Offer n i x y) :
    Saved p i (loss n x bs) (loss n y bs) := by
  have eq := s.tight o
  have up := a.update p
  have lo := lose s.marked.cut n y
  obtain ⟨tag,q,v,after,hit⟩ := o.label y
  have hi := lose after.cut n x
  have next := a.update q
  have incl : v = loss n x bs + hits (both x q) n → p i → q i :=
    fun yes => s.marked.cover after (s.least after yes) i
  simp only [Tight,Pooling.bit,Saved] at eq hit up next ⊢
  grind

theorem Sweep.withdraw (s : Sweep true n y bs mark p w)
    (o : Ordered n bs) (a : Offer n i x y) :
    Saved p i (loss n x bs) (loss n y bs) := by
  have eq := s.tight o
  have up := a.update p
  have hi := lose s.marked.cut n x
  obtain ⟨tag,q,v,before,hit⟩ := o.label x
  have lo := lose before.cut n y
  have next := a.update q
  have incl : v = loss n y bs + hits (both y q) n → q i → p i :=
    fun yes => before.cover s.marked (s.greatest before yes) i
  simp only [Tight,Pooling.bit,Saved] at eq hit up next ⊢
  grind

end Pinwheel.Collective.Hall
