import Pinwheel.Collective.FlowNoPilot

/-! Load, wait and extract all phases with no permanent pilot. The
sessions are ordinary checked programs at the cold boundary. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g l : List ι} {b : Bool} {j : ι}
  {p : States (Site ι)} {z : States ι}
  {t : Nat}

def session [DecidableEq ι] (g : List ι) (z : States ι) (t : Nat) :=
  paint (start z) ++ List.replicate t (store (Site ι)) ++ alternate g

theorem boot (c : Covers g) :
    MovesAt (rack g) initial (paint (start z)) (start z) := by
  intro i
  rw [arrive,paint,play,play,play,play]
  dsimp only
  by_cases m : i ∈ rack g
  · rw [third m,second m,stamp (p:=initial) m rfl]
    cases start z i <;> rfl
  have e : i = .pilot := by cases i <;> simp [rack,c _] at *
  subst i
  simp [next,update,start,initial,ink,reduce]

theorem standby [Nonempty ι] (c : Covers g) :
    MovesAt (rack g) (start z) (List.replicate t (store (Site ι))) (start z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact common (heard (i:=Site.now i) (by simp [rack,c _]) rfl)

theorem total [DecidableEq ι] :
    (session g z t).length = 2*g.length+6+t := by
  simp [session,paint,duration]
  omega

theorem aligned [DecidableEq ι] : Checked (session g z t) := by
  rw [session,paint,List.append_assoc]
  refine .inr ⟨[_],_,_ :: _,rfl,?_,?_⟩
  · exact valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩
  exact ⟨.inl rfl,fun _ => by simp [ink]⟩

theorem wrap [DecidableEq ι] [Nonempty ι] (c : Covers g) (u : g.Nodup) :
    Moves (rack g) (forget initial) (session g z t) (Screen.enroll (read z)) := by
  have r : MovesAt (rack g) initial (session g z t) (endAt g z) :=
    ((boot c).trans (standby c)).trans (reduced c u)
  refine ⟨_,certified aligned,?_⟩
  exact (synced.drop r).trans (stored c)

end Pinwheel.Collective.Flow.Capture
