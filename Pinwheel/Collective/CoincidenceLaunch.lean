import Pinwheel.Collective.CoincidenceCompact

/-! An end-to-end statement for inner product, with all four resources visible. -/
namespace Pinwheel.Collective.Coincidence

open Rectangle (Label Box dot Port atSlot wiring groups question reader)
open Duplex (Offer full)
variable {j k n : Nat} {bs cs : List Banks} {g : List Port} {i : Port}
open Rectangle (Side firstCode secondCode leftTest rightTest oddAt issue job prefixCost)
open Program.StreamingReady Pipeline
variable {x y : Label} {lhs rhs : List (Label → Bool)} {d : Nat}
  {u w : Port → List Checkpoint.Test} {start : Nat}
  {depth height : Nat} {b0 : Inhibit.Board depth Port} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout}
variable {m p : Nat}

def width (m k p : Nat) := (2*m+p)*2^k

def run (m k p : Nat) := send (k*(2*m)+p) (symbols 0 (Rectangle.blocks (2*m) k p))

theorem launch (a : p ≤ 2*m) (px : x.length = k*(2*m)+p) (py : y.length = k*(2*m)+p)
    (v : Joined b0 (wiring (interleave (plan m k p))) meter rx (oddAt (duration (width m k p)))
      start (run m k p x y) (code 0 m)) :
    Cadence.Sample rx (start+1) (arrive start (duration (width m k p)) (plan m k p) x y)
      (dot x y = true) := by
  obtain ⟨h,len⟩ := sharedBudget (k:=k) a
  obtain ⟨e,l,_⟩ := achieve (k:=k) a
  have t : code 0 m = code 0 (plan m k p).length := congrArg (code 0) l.symm
  rw [width,←len,t] at v
  rw [width,←len,←e _ _ px py]
  exact compact h px py v

theorem launchSize (a : p ≤ 2*m) :
    (wiring (interleave (plan m k p))).Nodup ∧
    (wiring (interleave (plan m k p))).length = pay (plan m k p)+3 ∧
    pay (plan m k p)+2*m = 2*width m k p ∧
    (extend (run m k p x y) (code 0 m)).length = duration (width m k p)+m := by
  refine ⟨Rectangle.uniquePorts,?_,?_,?_⟩
  · rw [Rectangle.portsNeeded,combined]
  · rw [(achieve a).2.2,width,Nat.mul_assoc]
  rw [extend,List.length_append,run,sendSize,(sharedBudget a).2,width,List.length_map,codeSize]

end Pinwheel.Collective.Coincidence
