import Pinwheel.Collective.CoincidenceMember

/-! Any sufficient common alphabet works with the same distribution of polls. -/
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

def send (n : Nat) (fs : List (Label → Bool)) (x y : Label) :=
  issue (alphabet fs) (alphabet fs)
    (compile n fs (leftTest question)) (compile n fs (rightTest question)) x y

def duration (w : Nat) := 1+2*(w+3)

theorem sendSize : (send n fs x y).length = duration fs.length := by
  rw [send,Rectangle.issueSize rfl]
  simp [alphabet,duration]

theorem compact (h : Enough n fs bs) (px : x.length = n) (py : y.length = n)
    (v : Joined b0 (wiring (interleave bs)) meter rx (oddAt (duration fs.length))
      start (send n fs x y) (code 0 bs.length)) :
    Cadence.Sample rx (start+1) (arrive start (duration fs.length) bs x y)
      (parity bs x y = true) := by
  have l : Side n (fs.length+2) (firstCode (alphabet fs)) (leftTest (bothTests n fs))
      (compile n fs (leftTest question)) := emits (b:=true)
  have r : Side n (fs.length+2) (secondCode (alphabet fs)) (rightTest (bothTests n fs))
      (compile n fs (rightTest question)) := emits (b:=false)
  obtain ⟨len,fit,e,t⟩ := Rectangle.publication (ls:=interleave bs) (x:=x) (y:=y) l r
  rw [len] at l r
  rw [←sendSize (x:=x) (y:=y) (n:=n)] at v ⊢
  have a : ∀ i, Standings.Member (wiring (interleave bs)) reader i →
      Checkpoint.awake (Duplex.play (wiring (interleave bs)) Duplex.initial (send n fs x y)).finish i =
        (question i).holds x y := by
    intro i m
    exact (Checkpoint.awakeAt Rectangle.roles m fit (Rectangle.same e)).trans
      ((Rectangle.testPair l r px py t).trans (recovered (covered h m) px py))
  have z := sample dedicated a v
  rw [installed] at z
  exact z

end Pinwheel.Collective.Coincidence
