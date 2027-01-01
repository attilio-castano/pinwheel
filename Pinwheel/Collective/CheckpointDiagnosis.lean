import Pinwheel.Collective.CheckpointPrivate

/-! The public polls determine how to program a private completed-read date. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member Column)
open Duplex (play initial Action next)
open Coincidence (Poll uses)
open Assignment (Roles)
variable {ι : Type} {g : List ι} {i : ι} {c o a : Field ι} {qs : List (Poll ι)}
  {us : List (Column ι)} {usq : List (ι → List Test)} {b locked : Bool}
  {w : List (Action ι)} {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))}

variable {ts : List (List Test)}

def offset (b : Bool) (d : Nat) (ts : List (List Test)) (xs : List Nat) :=
  if b then number (checks d ts xs) else ((checks d ts xs).all id).toNat

def Prepared (us : List (Column ι)) (usq : List (ι → List Test)) (i : ι) (b : Bool)
    (ts : List (List Test)) :=
  (∀ vs ∈ ts, vs.length = us.length) ∧ (usq.map fun u => u i) = ts.map (init b)

theorem Prepared.lengths (h : Prepared us usq i b ts) :
    ∀ u ∈ usq, (u i).length = us.length := by
  intro u v
  have e : u i ∈ (usq.map fun u => u i) := List.mem_map_of_mem v
  rw [h.2] at e
  obtain ⟨vs,t,z⟩ := List.mem_map.mp e
  rw [←z,initLength,h.1 vs t]

theorem diagnosis (z : Roles g c o) (m : Member g o i) (one : uses qs i = 1)
    (fit : ∀ i, f i < 2^us.length) (e : Standings.Same us.length f us)
    (p : 0 < us.length) (h : Prepared us usq i b ts) :
    debit g (prefixOf locked c o a (blocks us usq)) qs i =
      1 + offset b us.length ts (Standings.roster g c a us.length f) := by
  have a' : Standings.Aligned us.length f (slots (blocks us usq)) := by
    rw [layout]
    intro cols h
    rw [(List.mem_replicate.mp h).2]
    exact e
  rw [privateCost z m fit a',one,status,localBook h.lengths,h.2]
  have good : ∀ vs ∈ ts, vs ≠ [] := fun vs v => List.ne_nil_of_length_pos (by rw [h.1 _ v]; exact p)
  cases b
  · exact congrArg (1+·) silent
  exact congrArg (1+·) (index good)

end Pinwheel.Collective.Checkpoint
