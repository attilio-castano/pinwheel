import Pinwheel.Collective.FlowParityRows
import Pinwheel.Collective.FlowMark

/-! Report the computed reference while returning the entire logical
register and temporary site to their loaded state before terminal drain. -/
namespace Pinwheel.Collective.Flow.Polarity

open Duplex Colors

variable {n : Nat} {k z : SetOf n} {a b : Bool}

def start (z : SetOf n) := seed (load (encodeRef z true))

def prepare (z : SetOf n) (w : List (Selection n)) := start z :: program w

def reference (n : Nat) := fun j => j == some (none : Option (Fin n))

def normalize (n : Nat) := act (choose (some (emptySet n)))

variable {w : List (Selection n)}

theorem loaded :
    Moves (group (bank n)) (forget initial) (prepare z w) (packed z (execute z true w)) := by
  have k : group (bank n) ≠ [] := by simp [group]
  exact (seeded (load (encodeRef z true)) k).trans chain

theorem normal :
    Moves (group (bank n)) (packed z a) (normalize n) (packed z true) := by
  have k := change (z:=z) (a:=a) (u:=some (emptySet n))
  have e : outside z (emptySet n) = false := by simp [emptySet,outside]
  simpa [stepRef,e,normalize] using k

theorem present_ref : any (group (bank n)) (packed z a) (reference n) = a := by
  have k : some none ∈ group (bank n) := by simp [bank,group]
  unfold reference
  apply Bool.eq_iff_iff.mpr
  cases a <;> simp [any_iff,k,packed,store,load,encodeRef,bitState]

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {d c t : Nat} {b : Board d (Option (Option (Fin n)))}
  {p : Program} {h : Execution d p} {p' : Program} {rx : Execution c p'}

theorem device
    (e : Marked b h rx (group (bank n)) t (prepare z w) (reference n) (normalize n)) :
    let k := 3*w.length+4
    let v := execute z true w
    Moves (group (bank n)) (forget initial)
      (markAt (prepare z w) (reference n) (normalize n)) (packed z true) ∧
    Sample rx (t+1) (stamp t (k+1) (k+v.toNat)) (v = true) := by
  have m := loaded.sample normal present_ref e
  have u : (prepare z w).length + (normalize n).length = 3*w.length+4 := by
    rw [prepare,List.length_cons,length]; rfl
  rwa [u] at m

theorem lookup {f : SetOf n → Bool}
    (e : Marked b h rx (group (bank n)) t (prepare z (table f)) (reference n) (normalize n)) :
    let k := 3*(table f).length+4
    Sample rx (t+1) (stamp t (k+1) (k+(f z).toNat)) (f z = true) := by
  have h := (device e).2
  rwa [universal] at h

end Pinwheel.Collective.Flow.Polarity
