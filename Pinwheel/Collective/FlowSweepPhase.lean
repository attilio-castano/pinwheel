import Pinwheel.Collective.FlowRaw

/-! A pilot keeps a genuine early vote active throughout a sweep of
the sources. Renewing it with a marker alone would erase information. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g l : List ι} {b : Bool} {j : ι}

inductive Site (ι : Type) where
  | source (i : ι)
  | old (i : ι)
  | now (i : ι)
  | pilot
  deriving DecidableEq

def group (g : List ι) :=
  g.map Site.source ++ g.map Site.old ++ g.map Site.now ++ [.pilot]

variable [DecidableEq ι]

def record (both : Bool) (j : ι) : Action (Site ι) :=
  ⟨fun
     | .source i => if j == i then .right else .silent
     | .pilot => .left
     | _ => .silent,
   fun
     | .old i => ⟨false,j == i⟩
     | .now i => ⟨false,both && j == i⟩
     | _ => empty,
   full⟩

def mark (b : Bool) (s : Phase) := if b && !off s then Phase.b6 else s

def marked (b : Bool) (l : List ι) (p : States (Site ι)) : States (Site ι)
  | .old i => mark (l.contains i && !off (p (.source i))) (p (.old i))
  | .now i => mark (b && l.contains i && !off (p (.source i))) (p (.now i))
  | i => p i

variable {p : States (Site ι)} {h : List (Site ι)}

omit [DecidableEq ι] in
theorem cover (c : Covers g) : Covers (group g) := by
  intro r
  cases r <;> simp [group,c _]

omit [DecidableEq ι] in
theorem size : (group g).length = 3*g.length+1 := by
  simp [group]
  omega

theorem query (c : Covers h) (t : p .pilot = .live) :
    vote h (record b j) p = ⟨true,!off (p (.source j))⟩ := by
  have g (i : Site ι) : (offers (record b j) p i == .right) = true ↔
      i = .source j ∧ off (p (.source j)) = false := by
    cases i <;> simp [offers,state,record] <;> grind
  rw [vote]
  congr 1
  · apply List.any_eq_true.mpr
    exact ⟨.pilot,c _,by simp [offers,state,t,off,record]⟩
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,g,Bool.not_eq_true']
  simp [c _]

theorem fixed (s : Phase) (r d : Bool) :
    reduce (update s ⟨true,r⟩ full ⟨false,d⟩) = reduce (mark (d && r) s) := by
  cases s <;> cases d <;> cases r <;> rfl

theorem add (s : Phase) (v r : Bool) :
    mark r (mark v s) = mark (r || v) s := by
  cases s <;> cases v <;> cases r <;> rfl

theorem tick (c : Covers h) (t : p .pilot = .live) :
    synced (next h (record b j) (marked b l p)) (marked b (j::l) p) := by
  intro i
  rw [next,query c (show marked b l p .pilot = .live from t)]
  cases i <;> simp only [record,empty,marked,fixed,add,List.contains_cons]
  all_goals first | rfl | grind [mark]

theorem scan_back (c : Covers h) (t : p .pilot = .live) :
    MovesAt h p (l.reverse.map (record b)) (marked b l p) := by
  induction l
  · have e : marked b [] p = p := by funext i; cases i <;> simp [marked,mark]
    rw [e]
    exact fun _ => rfl
  rename_i j l ih
  rw [List.reverse_cons,List.map_append,List.map_singleton]
  exact ih.trans (w:=[record b j]) (tick c t)

theorem sweep (c : Covers h) (t : p .pilot = .live) :
    MovesAt h p (l.map (record b)) (marked b l p) := by
  have e := scan_back (b:=b) (l:=l.reverse) c t
  have u : marked b l.reverse p = marked b l p := by
    funext i; cases i <;> simp [marked]
  rwa [List.reverse_reverse,u] at e

end Pinwheel.Collective.Flow.Capture
