import Pinwheel.Collective.HallChange

/-! Predict every separate one-unit change from the two sweeps of the
original schedule. Paid means the extra unit goes entirely to shortage
exactly on marked rows. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {cs : List Bid}

theorem Ordered.label (o : Ordered n bs) (x : Allocation.Stream) :
    ∃ mark p w, Mark bs mark p w ∧ Tight n x bs p w := by
  obtain ⟨p,w,cut,tight⟩ := o.witness x
  exact ⟨_,_,_,cut.label.choose_spec,tight⟩

theorem Sweep.raise (s : Sweep true n x bs mark p w)
    (o : Ordered n bs) (change : Raise bs i cs) :
    Paid mark i (loss n x bs) (loss n x cs) := by
  have eq := s.tight o
  obtain ⟨z,new,price⟩ := change.forward s.marked
  have lo := lose new.cut n x
  obtain ⟨tag,q,v,after,hit⟩ := ((change.order.mp o).label x)
  obtain ⟨r,old,debit⟩ := change.backward after
  have hi := lose old.cut n x
  have incl : r = loss n x bs + hits (both x q) n → On tag i → On mark i :=
    fun yes => s.greatest old yes i
  simp only [Tight,Paid] at eq hit debit price ⊢
  grind

theorem Sweep.lower (s : Sweep false n x cs mark p w)
    (o : Ordered n cs) (change : Raise bs i cs) :
    Paid mark i (loss n x bs) (loss n x cs) := by
  have eq := s.tight o
  obtain ⟨z,old,price⟩ := change.backward s.marked
  have hi := lose old.cut n x
  obtain ⟨tag,q,v,before,hit⟩ := ((change.order.mpr o).label x)
  obtain ⟨r,new,debit⟩ := change.forward before
  have lo := lose new.cut n x
  have incl : r = loss n x cs + hits (both x q) n → On mark i → On tag i :=
    fun yes => s.least new yes i
  simp only [Tight,Paid] at eq hit debit price ⊢
  grind

theorem Paid.service (h : Paid mark i (loss n x bs) (loss n x cs))
    (change : Raise bs i cs) :
    (On mark i ∧ filled n (awards n x cs) = filled n (awards n x bs)) ∨
    (¬On mark i ∧ filled n (awards n x cs) = filled n (awards n x bs)+1) := by
  have := change.amount
  have := paid n x bs
  have := paid n x cs
  rcases h with ⟨yes,e⟩|⟨no,e⟩
  · exact Or.inl ⟨yes,by omega⟩
  exact Or.inr ⟨no,by omega⟩

end Pinwheel.Collective.Hall
