import Pinwheel.Collective.FlowBorrow

/-! Eliminate a permanent role. The installation rack has no pilot.
Its dummy coordinate is never read, driven, or counted in the site list. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g l : List ι} {b : Bool} {j : ι}
  {p : States (Site ι)} {z : States ι}
  [DecidableEq ι]

def alternate (g : List ι) :=
  g.map (takeTurn false) ++ [middle ι] ++
  g.map (takeTurn true) ++ [check ι] ++ [last ι]

theorem duration : (alternate g).length = 2*g.length+3 := by
  simp [alternate]
  omega

theorem copiesReady (i : ι) : opened g z (.now i) = .live := by
  simp [opened,pulse,marked,oldOnly,mark,start,update]

theorem release [Nonempty ι] (c : Covers g) :
    MovesAt (rack g) (marked false g (start z)) [middle ι] (opened g z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have t : gather g (marked false g (start z)) copies = true :=
    gather_iff.mpr ⟨.now i,by simp [rack,c _],by simp [marked,mark,start],rfl⟩
  have e : next (rack g) (middle ι) (marked false g (start z)) = opened g z := withVoice t
  intro j
  exact congrArg reduce (congrFun e j)

theorem witness (c : Covers g) (r : Site ι)
    (e : marked true g (opened g z) r = .a5) :
    gather g (marked true g (opened g z)) copies = true := by
  cases r
  · rename_i i
    apply gather_iff.mpr
    refine ⟨.now i,by simp [rack,c _],?_,rfl⟩
    change opened g z (.source i) = .a5 at e
    simp [marked,e,copiesReady,mark,off]
  all_goals first | contradiction | rename_i i
  all_goals cases h : z i <;> simp [marked,opened,pulse,start,mark,oldOnly,off,update,h,c i] at e

theorem endReady (i : Site ι) : known g z i ≠ .a4 ∧ known g z i ≠ .a5 := by
  unfold known pulse
  cases marked true g (opened g z) i <;> simp [update,Screen.nobody]

theorem reduced [Nonempty ι] (c : Covers g) (u : g.Nodup) :
    MovesAt (rack g) (start z) (alternate g) (endAt g z) := by
  have k : MovesAt (rack g) (start z) (g.map (takeTurn false)) (marked false g (start z)) :=
    lend c rfl (fun _ => rfl) u
  have m : MovesAt (rack g) (opened g z) (g.map (takeTurn true)) (marked true g (opened g z)) :=
    lend c rfl copiesReady u
  exact (((k.trans (release c)).trans m).trans (quietB (witness c))).trans (quietA c endReady)

theorem readout [Nonempty ι] (c : Covers g) (u : g.Nodup) :
    forget (arrive (rack g) (start z) (alternate g)) = Screen.enroll (read z) := by
  exact (synced.drop (reduced c u)).trans (stored c)

end Pinwheel.Collective.Flow.Capture
