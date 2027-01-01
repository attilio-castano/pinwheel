import Pinwheel.Collective.CheckpointCompiler

/-! A static second use of the live set. A dormant port can change phase but never wakes. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play empty)

variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {p a : Field ι}
  {ps : List (Field ι)} {w : List (Action ι)}

def awake (s : States ι) : Field ι := fun i => !off (s i)

def announce (p : Field ι) : Action ι :=
  ⟨fun i => if p i then .left else .silent,fun _ => empty,full⟩

def speak (g : List ι) (a p : Field ι) := g.any (fun i => a i && p i)

def sound (g : List ι) (a p : Field ι) : Pair := ⟨speak g a p,false⟩

def times (ps : List (Field ι)) (i : ι) := ps.countP fun p => p i

theorem preserve : awake (next g (announce p) s) = awake s := by
  funext i
  simp only [awake,next,announce]
  cases s i <;> simp [Duplex.update,off,full,empty] <;> split <;> rfl

theorem offerBack : offers (announce p) s i = if awake s i && p i then .left else .silent := by
  simp only [offers,Duplex.state,announce,awake]
  by_cases b : off (s i) = true <;> simp [b]

theorem voteBack : vote g (announce p) s = sound g (awake s) p := by
  simp [vote,offerBack,sound,speak]
  constructor
  · apply congrArg (List.any g)
    funext i
    split <;> simp_all <;> grind
  grind

theorem stays : awake (play g s (ps.map announce)).finish = awake s := by
  induction ps generalizing s
  · rfl
  rename_i p ps ih
  rw [List.map_cons,play,ih,preserve]

theorem hear : (play g s (ps.map announce)).words = ps.map (sound g (awake s)) := by
  induction ps generalizing s
  · rfl
  rename_i p ps ih
  rw [List.map_cons,play,ih,preserve,voteBack,List.map_cons]

end Pinwheel.Collective.Checkpoint
