import Pinwheel.Collective.CheckpointProtected

/-! A fixed interposed slot preserves the whole supplier tariff and all eligibility votes. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}
variable {flags : List (Field ι)} {picks : ι → Bool}
variable {w : List (Action ι)}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board)
variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {start : Nat} {bs : List Bool}

def sealedTape (c o a : Field ι) (rs : List (List (Entry ι))) :=
  tape c o a rs ++ [sealAll c o]

theorem sealedWord :
    extend (sealedTape c o a rs) flags = tape c o a rs ++ protect c o flags := by
  simp [extend,sealedTape,protect]

theorem reuse (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs)) (h : Dedicated g o flags)
    (j : yeses g (passes g c a d f rs) flags = bs)
    (v : Connected b0 g meter rx policy start (sealedTape c o a rs) flags) :
    Consumed b0 g rx policy start (sealedTape c o a rs) flags bs := by
  apply consume v
  rw [sealedTape,Duplex.concat,Duplex.chain]
  simp only [play]
  exact (after z (coverRemains z) h).trans ((gate z fit e h).trans j)

end Pinwheel.Collective.Checkpoint
