import Pinwheel.Collective.CheckpointFetch

/-! Each port can choose the private question independently of its public eligibility. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member Column)
open Duplex (play initial Action next)
open Coincidence (Poll uses)
open Assignment (Roles)
variable {ι : Type} {g : List ι} {i : ι} {c o a : Field ι} {qs : List (Poll ι)}
  {us : List (Column ι)} {usq : List (ι → List Test)} {b locked : Bool}
  {w : List (Action ι)} {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))}

variable {ts : List (List Test)} {ns : List Nat} {bs : Field ι}

def annotate (bs : Field ι) (usq : List (ι → List Test)) :=
  usq.map (fun u i => init (bs i) (u i))

theorem prepares (h : ∀ u ∈ usq, (u i).length = us.length) :
    Prepared us (annotate bs usq) i (bs i) (usq.map fun u => u i) := by
  constructor
  · intro vs t
    obtain ⟨u,p,rfl⟩ := List.mem_map.mp t
    exact h u p
  simp [annotate,Function.comp_def]

theorem invariant :
    (evaluate d (ts.map (init b)) ns).pass = (evaluate d ts ns).pass ∧
    (evaluate d (ts.map (init b)) ns).unspent = (evaluate d ts ns).unspent := by
  induction ts generalizing ns
  · exact ⟨rfl,rfl⟩
  rename_i v ts ih
  obtain ⟨t,u⟩ := ih (ns:=ns.tail)
  rw [List.map_cons,evaluate,evaluate,marked]
  simp only [link,t,u]
  split <;> simp_all

theorem sameChoice (h : ∀ u ∈ usq, (u i).length = us.length) :
    let headers := Standings.roster g c a us.length f
    (book i (blocks us (annotate bs usq)) headers).pass =
      (book i (blocks us usq) headers).pass := by
  dsimp only
  have e := prepares (bs:=bs) h
  rw [localBook e.lengths,localBook h,e.2]
  exact invariant.1

end Pinwheel.Collective.Checkpoint
