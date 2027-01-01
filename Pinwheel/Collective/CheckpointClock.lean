import Pinwheel.Collective.CheckpointReading

/-! Parallel clocks for arbitrary suppliers, first failures and continuing listeners. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

open Program.StreamingReady Pipeline
variable {depth height : Nat} {b0 : Inhibit.Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {start : Nat} {claim : ι → Nat → Nat → Nat → Prop}

def report (g : List ι) (c o a : Field ι) (d : Nat) (f : ι → Nat)
    (rs : List (List (Entry ι))) (claim : ι → Nat → Nat → Nat → Prop)
    (i : ι) (n r u : Nat) :=
  if o i then
    let v := status g c a d f rs i
    n-r = 1+v.paid ∧ u = 1+v.unspent
  else claim i n r u

theorem valid (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs))
    (native : Standings.Valid g c (standard c a rs) claim) :
    Standings.Valid g (Assignment.everyone c o) (tape c o a rs) (report g c o a d f rs claim) := by
  intro i hi
  unfold report
  cases b : o i
  · have h : Member g c i := ⟨hi.1,by simpa [Assignment.everyone,b] using hi.2⟩
    have p := priceAt (rs:=rs) (a:=a) z h
    simp only [Assignment.priceAt,Standings.record,Prod.mk.injEq] at p
    rw [p.1,p.2.1,p.2.2]
    exact native i h
  · exact prices z ⟨hi.1,b⟩ fit e

theorem physical (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs))
    (native : Standings.Valid g c (standard c a rs) claim)
    (v : Standings.Connected b0 g meter rx policy start d rs.length (tape c o a rs)) :
    Standings.Delivers b0 g (Assignment.everyone c o) rx policy start d rs.length
      (Standings.roster g c a d f) (report g c o a d f rs claim) := by
  have w := publicTrace (rs:=rs) (a:=a) z
  unfold assembled standard at w
  have h := width (c:=c) (o:=o) (a:=a) e
  have l : (slots rs).length = rs.length := List.length_map keys
  obtain ⟨obs,dates,sample⟩ := Duplex.physical v.ready v.clear v.still v.measure v.query
  have b := Standings.selected (g:=g) (t:=start) (c:=c) (a:=a) fit e
  rw [l] at b
  rw [w,b,h] at sample
  refine ⟨?_,sample,?_⟩
  · rw [←h,obs,←Duplex.size g initial (tape c o a rs),List.take_left,w]
    simpa only [l] using Standings.sorted (g:=g) (c:=c) (a:=a) fit e
  · intro i hi
    rw [←h]
    exact ⟨_,_,dates.relays i hi.1,dates.detectors i hi.1,valid z fit e native i hi⟩

end Pinwheel.Collective.Checkpoint
