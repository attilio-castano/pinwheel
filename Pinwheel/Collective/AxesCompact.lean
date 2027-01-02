import Pinwheel.Collective.AxesSchedule

/-! One data marker for both zero cases saves a comparison on each winning row. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Rectangle (Port wiring oddAt)
open Coincidence (interleave duration code send Joined arrive)
open Program.StreamingReady Pipeline
variable {start : Nat} {depth height : Nat} {b0 : Inhibit.Board depth Port} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout}

def issue (d e : Nat) (x y : Label) := send (d+e) (alphabet d e) x y

def install (d e : Nat) := wiring (interleave [schedule d e])

theorem execute (p : 0 < d) (q : 0 < e) (a : x.length = d+e) (c : y.length = d+e)
    (v : Joined b0 (install d e) meter rx (oddAt (duration (w d e))) start
      (issue d e x y) (code 0 1)) :
    Cadence.Sample rx (start+1) (arrive start (duration (w d e)) [schedule d e] x y)
      (dot x y = true) := by
  obtain ⟨_,s,h,_⟩ := solution p q
  have t : (alphabet d e).length = w d e := alphabetSize
  rw [←t] at v ⊢
  have z := Coincidence.compact h a c v
  simpa only [Coincidence.parity,Bool.xor_false,s _ _ a c] using z

theorem resources (p : 0 < d) (q : 0 < e) :
    (install d e).Nodup ∧ (install d e).length = cost d e+3 ∧
    (Coincidence.extend (issue d e x y) (code 0 1)).length = duration (w d e)+1 := by
  obtain ⟨_,_,_,h⟩ := solution p q
  unfold install
  rw [Rectangle.portsNeeded,Coincidence.combined]
  exact ⟨Rectangle.uniquePorts,by simp [Coincidence.pay,h],
    by simp [Coincidence.extend,issue,Coincidence.sendSize,Coincidence.codeSize,alphabetSize,w]⟩

end Pinwheel.Collective.Axes
