import Pinwheel.Collective.RectangleSides

/-! The parity of static group votes reaches the receiver of the same packet. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
open Checkpoint (Test Entry blocks slots tape passes status readMask yeses count)
variable {ι : Type} {g : List ι} {i : ι} {c a o v p : Field ι} {flags : List (Field ι)}
  {τ : ι → Box} {d n : Nat} {f : ι → Nat} {x y : Label} {ls : List (List Box)}
  {us : List (Column ι)} {u w : ι → List Test} {zs : List Nat}
variable {lhs rhs : List (Label → Bool)} {filt : ι → Label → Bool}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
variable {depth height : Nat} {b0 : Inhibit.Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
variable {start : Nat}

def program (c o a : Field ι) (us : List (Column ι)) (u w : ι → List Test) :=
  tape c o a (Checkpoint.blocks us [u,w])

def arrive (t n : Nat) (ls : List (List Box)) (x y : Label) :=
  stamp t (n+ls.length) (n+count (votesOf ls x y))

theorem physical (roles : Assignment.Roles g c o) (fit : ∀ i, f i < 2^us.length)
    (aligned : Standings.Same us.length f us) (h : Checkpoint.Dedicated g o flags)
    (l : Side n us.length lhs (leftTest τ) u) (r : Side n us.length rhs (rightTest τ) w)
    (px : x.length = n) (py : y.length = n)
    (showing : Shown us.length lhs rhs (Standings.roster g c a us.length f) x y)
    (v : Checkpoint.Connected b0 g meter rx (oddAt (program c o a us u w).length) start
      (program c o a us u w) flags) :
    let len := (program c o a us u w).length
    let groupList := panel g τ flags
    Cadence.Sample rx (start+1) (arrive start len groupList x y) (read groupList x y = true) := by
  have e : yeses g (passes g c a us.length f (Checkpoint.blocks us [u,w])) flags =
      votesOf (panel g τ flags) x y := decode h fun _ _ => testPair l r px py showing
  have k := (Checkpoint.invoke roles fit (same aligned) h e v).2.2
  dsimp only [arrive]
  rw [show (panel g τ flags).length = flags.length by simp [panel]]
  unfold program at k
  rw [oddRead] at k
  exact k

end Pinwheel.Collective.Rectangle
