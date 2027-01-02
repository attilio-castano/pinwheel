import Pinwheel.Collective.CheckpointCorner

/-! Interleave independent listener programs without changing the standing order. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}
variable {us : List (Column ι)} {u : ι → List Test} {usq : List (ι → List Test)}

def atTest (u : ι → List Test) (j : Nat) (i : ι) := (u i)[j]?.getD ⟨false,false,false⟩

def build (us : List (Column ι)) (u : ι → List Test) : List (Entry ι) :=
  List.ofFn fun j : Fin us.length =>
    ⟨⟨us[j],fun i => (atTest u j i).drive,fun i => (atTest u j i).test⟩,
      fun i => (atTest u j i).stop⟩

def blocks (us : List (Column ι)) (usq : List (ι → List Test)) := usq.map (build us)

def evaluate (d : Nat) : List (List Test) → List Nat → Result
  | [],_ => unit
  | vs::ts,zs => link (row vs (Listen.encode d (zs.headD 0))) (evaluate d ts zs.tail)

theorem buildLength : (build us u).length = us.length := by
  simp [build]

theorem buildKeys : keys (build us u) = us := by
  simp [keys,build,List.map_ofFn,Function.comp_def]

theorem compiled (e : (u i).length = us.length) : (build us u).map (command i) = u i := by
  apply List.ext_getElem (by simp [e,buildLength])
  intro j a b
  simp [build,command,atTest,List.getElem?_eq_getElem b]

theorem layout : slots (blocks us usq) = List.replicate usq.length us := by
  induction usq
  · rfl
  rename_i p ps ih
  change keys (build us p) :: slots (blocks us ps) = _
  rw [buildKeys,ih,List.length_cons,List.replicate_succ]

theorem localBook (h : ∀ u ∈ usq, (u i).length = us.length) :
    book i (blocks us usq) zs = evaluate us.length (usq.map fun u => u i) zs := by
  induction usq generalizing zs
  · rfl
  rename_i p ps ih
  change book i (build us p :: blocks us ps) zs = _
  rw [book,receipt,buildLength,compiled (h p List.mem_cons_self),List.map_cons,evaluate]
  rw [ih fun q v => h q (List.mem_cons_of_mem _ v)]

end Pinwheel.Collective.Checkpoint
