import Pinwheel.Collective.CheckpointDiagnosis

/-! Read the first failed row or the final match from a single date after the designated poll. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member Column)
open Duplex (play initial Action next)
open Coincidence (Poll uses)
open Assignment (Roles)
variable {ι : Type} {g : List ι} {i : ι} {c o a : Field ι} {qs : List (Poll ι)}
  {us : List (Column ι)} {usq : List (ι → List Test)} {b locked : Bool}
  {w : List (Action ι)} {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))}
open Program.StreamingReady Pipeline
open Inhibit (Board fetched)
open Coincidence (Joined)
variable {ts : List (List Test)} {depth height : Nat} {b0 : Board depth ι}
  {prog readout : Program} {meter : Execution depth prog}
  {rx : Execution height readout} {policy : Skew.Line} {t n j : Nat}

def readDate (t n j : Nat) := Duplex.stop t n + (n-(1+j))*4+4

def unpack (t n r : Nat) := n - (r-Duplex.stop t n-4)/4 - 1

theorem decode (h : 1+j ≤ n) : unpack t n (readDate t n j) = j := by
  unfold unpack readDate
  omega

theorem fetchedAt (m : i ∈ g) (e : debit g w qs i = 1+j)
    (v : Joined b0 g meter rx policy t w qs) :
    let n := w.length+qs.length
    fetched (b0.r i) (readDate t n j) ∧ unpack t n (readDate t n j) = j := by
  have r := (Coincidence.physical v).2.1.relays i m
  have b := (Duplex.price g initial (Coincidence.extend w qs) i).1
  rw [Coincidence.result.2.2.1] at b
  have b' : debit g w qs i ≤ (Coincidence.extend w qs).length := b
  rw [e,Coincidence.extend,List.length_append,List.length_map] at b'
  refine ⟨?_,decode b'⟩
  rw [readDate,←e]
  exact r

theorem diagnostic (z : Roles g c o) (m : Member g o i) (one : uses qs i = 1)
    (fit : ∀ i, f i < 2^us.length) (e : Standings.Same us.length f us)
    (p : 0 < us.length) (h : Prepared us usq i b ts)
    (v : Joined b0 g meter rx policy t (prefixOf locked c o a (blocks us usq)) qs) :
    let n := (prefixOf locked c o a (blocks us usq)).length + qs.length
    let j := offset b us.length ts (Standings.roster g c a us.length f)
    fetched (b0.r i) (readDate t n j) ∧ unpack t n (readDate t n j) = j := by
  exact fetchedAt m.1 (diagnosis z m one fit e p h) v

end Pinwheel.Collective.Checkpoint
