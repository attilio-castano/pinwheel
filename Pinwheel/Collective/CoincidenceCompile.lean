import Pinwheel.Collective.CoincidenceBlocks

/-! Turn column covers into fixed tests. The first physical position carries priority and the last carries the stop. -/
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
open Rectangle (Spans monitor accepted)
variable {fs : List (Label → Bool)} {f : Label → Bool} {b : Bool} {z : Port → Label → Bool}

def alphabet (fs : List (Label → Bool)) := fs ++ [fun _ => false]

def compile (n : Nat) (fs : List (Label → Bool)) (z : Port → Label → Bool) (i : Port) :=
  Checkpoint.ask false :: monitor n fs (z i)

def actual (n : Nat) (fs : List (Label → Bool)) (b : Bool) (z : Port → Label → Bool)
    (i : Port) :=
  accepted (compile n fs z i) ((fun _ => b)::alphabet fs)

def bothTests (n : Nat) (fs : List (Label → Bool)) (i : Port) : Box :=
  ⟨actual n fs true (leftTest question) i,actual n fs false (rightTest question) i⟩

theorem emits : Side n (fs.length+2) ((fun _ => b)::alphabet fs) (actual n fs b z)
    (compile n fs z) := by
  exact ⟨by simp [alphabet],fun i => by simp [compile,monitor],fun i _ _ => rfl⟩

theorem accurate (e : Spans n fs (z i)) (a : x.length = n) :
    actual n fs b z i x = z i x := by
  apply Bool.eq_iff_iff.mpr
  rw [actual,compile,Rectangle.earlier rfl,alphabet,Rectangle.detects]
  simp only [Checkpoint.ask,Bool.false_eq_true,and_false,false_or]
  constructor
  · rintro ⟨h,_,t,u⟩
    exact Rectangle.allowed.mp u _ a t
  intro t
  obtain ⟨h,m,p,d⟩ := e _ a t
  exact ⟨h,m,p,Rectangle.allowed.mpr d⟩

theorem recovered (h : Filters n fs (question i)) (a : x.length = n) (c : y.length = n) :
    (bothTests n fs i).holds x y = (question i).holds x y := by
  unfold Box.holds
  exact congr (congrArg Bool.and (accurate (z:=leftTest question) (i:=i) (b:=true) h.1 a))
    (accurate (z:=rightTest question) (i:=i) (b:=false) h.2 c)

end Pinwheel.Collective.Coincidence
