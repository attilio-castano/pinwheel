import Pinwheel.Collective.FlowEvent

/-! Connect two banks of sites to one public line and one renewal driver. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex

variable {ι κ : Type} {fine : Bool} {s : States ι} {t : States κ}
  {p : States (ι ⊕ κ)} {g : List ι} {h : List κ}
  {u : Action ι} {v : Action κ} {k r w : Pair}

def bus (g : List ι) (h : List κ) := g.map Sum.inl ++ h.map Sum.inr

def pair (u : Action ι) (v : Action κ) (k : Pair) : Action (ι ⊕ κ) :=
  ⟨Sum.elim u.offer v.offer,Sum.elim u.drop v.drop,k⟩

def event (g : List ι) (s : States ι) (u : Action ι) (r : Pair) : Event ι :=
  ⟨s,u.drop,vote g u s,u.keep,r⟩

def Tracks (fine : Bool) (p : States (ι ⊕ κ)) (s : States ι) (t : States κ) :=
  (∀ i, project fine (p (.inl i)) = project fine (s i)) ∧
  (∀ j, project fine (p (.inr j)) = project fine (t j))

def Intact (fine : Bool) (g : List ι) (h : List κ) (s : States ι) (t : States κ)
    (p : States (ι ⊕ κ)) (u : Action ι) (v : Action κ) (r w k : Pair) :=
  let b := bus g h
  let a := pair u v k
  Reads (vote b a p) (vote g u s) r ∧ Reads (vote b a p) (vote h v t) w ∧
    Tracks fine (next b a p) (next g u s) (next h v t)

theorem project_off {x y : Phase} (a : project fine x = project fine y) : off x = off y := by
  cases fine <;> cases x <;> cases y <;> first | rfl | contradiction

theorem project_after {x y : Phase} (a : project fine x = project fine y) (f c d : Pair) :
    project fine (update x f c d) = project fine (update y f c d) := by
  cases fine
  · exact after a f c d
  change x = y at a
  rw [a]

theorem Tracks.left (a : Tracks fine p s t) (i : ι) :
    offers (pair u v k) p (.inl i) = offers u s i := by
  simp [offers,state,pair,project_off (a.1 i)]

theorem Tracks.right (a : Tracks fine p s t) (j : κ) :
    offers (pair u v k) p (.inr j) = offers v t j := by
  simp [offers,state,pair,project_off (a.2 j)]

theorem Tracks.vote (a : Tracks fine p s t) :
    vote (bus g h) (pair u v k) p = overlay (vote g u s) (vote h v t) := by
  simp [Duplex.vote,bus,overlay,List.any_map,a.left,a.right,Function.comp_def]

theorem swap {f m : Pair} : overlay f m = overlay m f := by
  simp [overlay,Bool.or_comm]

theorem shared (a : Tracks fine p s t) :
    Intact fine g h s t p u v r w k ↔
    (event g s u r).safe fine (vote h v t) k ∧
    (event h t v w).safe fine (vote g u s) k := by
  simp only [Intact,Tracks,next,a.vote,Event.safe,event]
  have l := fun i => project_after (a.1 i)
  have m := fun i => project_after (a.2 i)
  simp only [pair,Sum.elim_inl,Sum.elim_inr,l,m,swap (f:=vote h v t) (m:=vote g u s)]
  grind

end Pinwheel.Collective.Flow.Share
