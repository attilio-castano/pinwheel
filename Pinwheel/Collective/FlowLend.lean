import Pinwheel.Collective.FlowRetain

/-! There is no pilot in the installed group. Copy i emits the A pulse
on its own turn before taking any new hold at that same slot. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g l : List ι} {b : Bool} {j : ι}
  {p : States (Site ι)} {z : States ι}

def rack (g : List ι) := g.map Site.source ++ g.map Site.old ++ g.map Site.now

def takeTurn [DecidableEq ι] (b : Bool) (j : ι) : Action (Site ι) :=
  { record b j with offer := fun
     | .source i => if j == i then .right else .silent
     | .now i => if j == i then .left else .silent
     | _ => .silent }

theorem sites : (rack g).length = 3*g.length := by
  simp [rack]
  omega

theorem turn [DecidableEq ι] (c : Covers g) (t : p (.now j) = .live) :
    vote (rack g) (takeTurn b j) p = ⟨true,!off (p (.source j))⟩ := by
  have z (i : Site ι) : (offers (takeTurn b j) p i == .right) = true ↔
      i = .source j ∧ off (p (.source j)) = false := by
    cases i <;> simp [offers,state,takeTurn] <;> grind
  rw [vote]
  congr 1
  · exact List.any_eq_true.mpr ⟨.now j,by simp [rack,c _],by simp [offers,state,t,takeTurn,off]⟩
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,z,Bool.not_eq_true']
  exact ⟨fun ⟨_,_,_,e⟩ => e,fun e => ⟨.source j,by simp [rack,c _],rfl,e⟩⟩

theorem stepTurn [DecidableEq ι] (c : Covers g) (t : p .pilot = .live)
    (r : ∀ i, p (.now i) = .live) (e : j ∉ l) :
    synced (next (rack g) (takeTurn b j) (marked b l p)) (marked b (j::l) p) := by
  have k : marked b l p (.now j) = .live := by simp [marked,e,r,mark]
  have eq : next (rack g) (takeTurn b j) (marked b l p) =
      next (group g) (record b j) (marked b l p) := by
    funext i
    rw [next,next,turn c k,query (cover c) (show marked b l p .pilot = .live from t)]
    rfl
  rw [eq]
  exact tick (cover c) t

theorem lendBack [DecidableEq ι] (c : Covers g) (t : p .pilot = .live)
    (r : ∀ i, p (.now i) = .live) (u : l.Nodup) :
    MovesAt (rack g) p (l.reverse.map (takeTurn b)) (marked b l p) := by
  induction l
  · have e : marked b [] p = p := by funext i; cases i <;> simp [marked,mark]
    rw [e]
    exact fun _ => rfl
  rename_i j l ih
  rw [List.reverse_cons,List.map_append,List.map_singleton]
  obtain ⟨f,a⟩ := List.nodup_cons.mp u
  exact (ih a).trans (w:=[takeTurn b j]) (stepTurn c t r f)

theorem lend [DecidableEq ι] (c : Covers g) (t : p .pilot = .live)
    (r : ∀ i, p (.now i) = .live) (u : g.Nodup) :
    MovesAt (rack g) p (g.map (takeTurn b)) (marked b g p) := by
  have nd : g.reverse.Nodup := List.pairwise_reverse.mpr (u.imp (fun e => Ne.symm e))
  have e := lendBack (b:=b) c t r nd
  have v : marked b g.reverse p = marked b g p := by
    funext i; cases i <;> simp [marked]
  rwa [List.reverse_reverse,v] at e

end Pinwheel.Collective.Flow.Capture
