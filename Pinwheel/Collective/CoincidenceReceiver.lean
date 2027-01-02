import Pinwheel.Collective.CoincidenceBanks

/-! A one-bit output for a static panel of two-contact queries on two winning labels. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot)
open Standings (Field Member Column)
open Duplex (Pair Offer Action play initial full empty)
open Checkpoint (awake count)
variable {ι : Type} {g : List ι} {i : ι} {a c o : Field ι} {τ : ι → Box}
  {q : Poll ι} {qs : List (Poll ι)} {s : Offer}
variable {n d j : Nat} {x y : Label} {b : Banks} {bs : List Banks}
open Program.StreamingReady Pipeline
open Rectangle (Side Shown leftTest rightTest oddAt program)
variable {depth height : Nat} {b0 : Inhibit.Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {start : Nat}
variable {lhs rhs : List (Label → Bool)} {u w : ι → List Checkpoint.Test}
  {us : List (Column ι)} {f : ι → Nat}

def arrive (t n : Nat) (bs : List Banks) (x y : Label) :=
  Rectangle.arrive t n (bs.map pairs) x y

theorem sample (d : Dedicated g o qs) {as : List (Action ι)}
    (h : ∀ i, Member g o i → awake (play g initial as).finish i = (τ i).holds x y)
    (v : Joined b0 g meter rx (oddAt as.length) start as qs) :
    Cadence.Sample rx (start+1) (arrive start as.length (panel g τ qs) x y)
      (parity (panel g τ qs) x y = true) := by
  have t := (physical v).2.2
  rw [charged d h,Rectangle.oddRead,expand] at t
  dsimp only [arrive,Rectangle.arrive]
  rw [List.length_map,show (panel g τ qs).length = qs.length by simp [panel]]
  exact t

theorem deliver (roles : Assignment.Roles g c o) (fit : ∀ i, f i < 2^us.length)
    (aligned : Standings.Same us.length f us) (e : Dedicated g o qs)
    (l : Side n us.length lhs (leftTest τ) u) (r : Side n us.length rhs (rightTest τ) w)
    (px : x.length = n) (py : y.length = n)
    (showing : Shown us.length lhs rhs (Standings.roster g c a us.length f) x y)
    (v : Joined b0 g meter rx (oddAt (program c o a us u w).length) start
      (program c o a us u w) qs) :
    let len := (program c o a us u w).length
    let banks := panel g τ qs
    Cadence.Sample rx (start+1) (arrive start len banks x y) (parity banks x y = true) := by
  apply sample e _ v
  intro i hi
  exact (Checkpoint.awakeAt roles hi fit (Rectangle.same aligned)).trans
    (Rectangle.testPair l r px py showing)

end Pinwheel.Collective.Coincidence
