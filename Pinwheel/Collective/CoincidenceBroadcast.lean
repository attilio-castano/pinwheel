import Pinwheel.Collective.CoincidenceInstall

/-! One RX for every coincidence schedule. No hypothesis about how its rectangles overlap. -/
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

theorem broadcast (l : Side n d (firstCode lhs) (leftTest question) u)
    (r : Side n d (secondCode rhs) (rightTest question) w)
    (px : x.length = n) (py : y.length = n)
    (v : Joined b0 (wiring (interleave bs)) meter rx (oddAt (issue lhs rhs u w x y).length)
      start (issue lhs rhs u w x y) (code 0 bs.length)) :
    Cadence.Sample rx (start+1) (arrive start (issue lhs rhs u w x y).length bs x y)
      (parity bs x y = true) := by
  obtain ⟨len,fit,e,t⟩ := Rectangle.publication (ls:=interleave bs) (x:=x) (y:=y) l r
  rw [len] at l r
  have h := deliver Rectangle.roles fit e dedicated l r px py t v
  simpa only [installed,issue] using h

theorem universal (px : x.length = n) (py : y.length = n)
    (v : Joined b0 (wiring (interleave bs)) meter rx (oddAt (prefixCost n)) start
      (job n x y) (code 0 bs.length)) :
    Cadence.Sample rx (start+1) (arrive start (prefixCost n) bs x y) (parity bs x y = true) := by
  rw [←Rectangle.priceJob (x:=x) (y:=y)] at v ⊢
  exact broadcast (lhs:=Rectangle.alphabet n) (rhs:=Rectangle.alphabet n)
    (Rectangle.askEach (b:=true)) (Rectangle.askEach (b:=false)) px py v

theorem resources :
    (wiring (interleave bs)).length = pay bs+3 ∧
    (extend (job n x y) (code 0 bs.length)).length = prefixCost n+bs.length ∧
    (wiring (interleave bs)).Nodup := by
  rw [Rectangle.portsNeeded,combined]
  exact ⟨rfl,by simp [extend,Rectangle.priceJob,codeSize],Rectangle.uniquePorts⟩

end Pinwheel.Collective.Coincidence
