import Pinwheel.Collective.CoverageWire
import Pinwheel.Collective.CalendarRange

/-! An end-to-end theorem from a family of private supplies to two
BUSY falls in the paired Ready model. The TX sources must deliver
the specified words synchronously. The drain uses the same guard
profiles and no intervention between groups. -/
namespace Pinwheel.Collective.Feedback.Coverage

open Calendar (Counts counts)
open Drain (time Curve)
open PairClock Program.StreamingReady

def gaps (z : Counts) := z.starts - z.finalBit.toNat

def dc (k : Nat) (z : Counts) :=
  17 + 12*(k-z.slots) - 6*gaps z + 6*z.finalBit.toNat

def de (k : Nat) (z : Counts) :=
  22 + 12*(k-z.slots) - gaps z/2 + 6*z.finalBit.toNat

def latest (k : Nat) := 22+12*k

variable {k : Nat} {z : Counts}

theorem limits (ok : z.Valid k) : gaps z ≤ k-z.slots ∧ z.slots ≤ k ∧
    dc k z < de k z ∧ de k z ≤ latest k := by
  unfold Counts.Valid at ok
  unfold dc de latest gaps
  omega

theorem worst (k : Nat) : de k ⟨0,0,false⟩ = latest k := by
  simp [de,gaps,latest]

theorem predicts (ok : z.Valid k) :
    time (mark z.finalBit) (3+2*(k-z.slots)-gaps z) (1+(k-z.slots)+z.finalBit.toNat) =
      (dc k z,de k z) := by
  obtain ⟨n,r,b⟩ := z
  cases b
  all_goals simp only [time,show Drain.curve (mark false) = ⟨0,1,1,1,10,0,0,0,0,0⟩ from rfl,
    show Drain.curve (mark true) = ⟨2,5,6,7,6,2,2,30,4,3⟩ from rfl]
  all_goals simp [Curve.dc,Curve.de,Curve.offset,Counts.Valid,dc,de,gaps] at ok ⊢
  all_goals first | omega | split <;> omega

variable {α : Type} (x : List α) (xs : List (List α)) (f : α → Bool)
  (others : List (α → Bool))
variable {a t : Nat} {p d : Program} {h : Pair a p d}

def origin (t k s : Nat) := t+4*(3*s+18*k-3)

structure Result (h : Pair a p d) (u k : Nat) (z : Counts) : Prop where
  valid : z.Valid k
  observed : Drain.Observed h u (dc k z) (de k z)
  deadline : max (dc k z) (de k z) ≤ latest k

theorem applied (bs : List Bool) (gs : List (List Bool))
    (ok : Drain.Correct) (cfg : Drain.Config p d)
    (l : Armed c h.left t 0) (r : Armed e h.right t 0) (go : Wired h t true)
    (line : Symbols h (t+4) (packet bs gs))
    (cl : (h.left.state (t+2)).remaining.toNat = budgetC (gs.length+1) (tests (bs::gs)))
    (er : (h.right.state (t+2)).remaining.toNat = budgetE (gs.length+1) (tests (bs::gs)))
    (idle : Drain.Clear h (origin t (gs.length+1) (tests (bs::gs))) (latest (gs.length+1))) :
    Result h (origin t (gs.length+1) (tests (bs::gs))) (gs.length+1) (counts (results (bs::gs))) := by
  let rs := results (bs::gs)
  let z := counts rs
  have len : rs.length = gs.length+1 := by simp [rs,results]
  have valid : z.Valid (gs.length+1) := len ▸ Counts.valid rs
  obtain ⟨land,pl,pr,cFee,eFee⟩ := accounting bs gs
  have cut := Drain.ready l r go line (cl.trans cFee.symm) (er.trans eFee.symm) pl pr
  change Drain.Coupled h (t+4+4*(packet bs gs).length)
    ⟨run first (packet bs gs),left rs,right rs⟩ at cut
  have epoch : t+4+4*(packet bs gs).length = origin t (gs.length+1) (tests (bs::gs)) := by
    have := length bs gs
    unfold origin
    omega
  rw [land,epoch] at cut
  have stops := Drain.predicts ok (mark z.finalBit) pl pr
  have eq : time (mark z.finalBit) (left rs) (right rs) =
      (dc (gs.length+1) z,de (gs.length+1) z) := by
    rw [left,right,len]
    exact predicts valid
  rw [eq] at stops
  obtain ⟨_,_,lt,le⟩ := limits valid
  have lim : max (dc (gs.length+1) z) (de (gs.length+1) z) ≤ latest (gs.length+1) := by omega
  exact ⟨valid,Drain.measure cfg cut idle stops lim,lim⟩

theorem coverage (ok : Drain.Correct) (cfg : Drain.Config p d)
    (l : Armed c h.left t 0) (r : Armed e h.right t 0) (go : Wired h t true)
    (line : Symbols h (t+4) (wire x xs f others))
    (cl : (h.left.state (t+2)).remaining.toNat = budgetC (xs.length+1) (width (x::xs)))
    (er : (h.right.state (t+2)).remaining.toNat = budgetE (xs.length+1) (width (x::xs)))
    (idle : Drain.Clear h (origin t (xs.length+1) (width (x::xs))) (latest (xs.length+1))) :
    Result h (origin t (xs.length+1) (width (x::xs))) (xs.length+1)
      (counts (bitmap x xs f others)) := by
  rw [meet,send] at line
  have got := applied _ _ ok cfg l r go line
  rw [volume,List.length_map,distribution] at got
  exact got cl er idle

end Pinwheel.Collective.Feedback.Coverage
