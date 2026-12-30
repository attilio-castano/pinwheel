import Pinwheel.Collective.PlanarRelease

/-! The shared calendar realizes every profile within the layout bounds. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

variable (g : Least D G) (small : Narrow D) (inside : Inside D M)
include g small

include inside in
theorem Least.move (h : Profile D f) (time : t < D.n) (l : Visit D G t x (x+1) i (f i)) :
    emit D M G f t (x%D.k) = true := by
  rw [emit.read]; refine ⟨g.available small inside time l,?_⟩
  rintro a b ⟨y,eq,s⟩
  have same := small _ time _ _ _ _ (g.edge time s.go) (g.edge time l) eq
  subst y
  have ⟨le,lt⟩ := g.compare time l s.wait
  have := h.fifo _ _ l.cell.lo le s.go.cell.hi; omega

theorem Least.stay (M) (h : Profile D f) (time : t < D.n) (l : Visit D G t x x i (f i)) :
    emit D M G f t (x%D.k) = false := by
  apply (Bool.not_eq_true _).mp
  rw [emit.read]; rintro ⟨ok,read⟩
  obtain ⟨a,b,y,eq,s⟩ := ok.2 ⟨_,_,_,rfl,l⟩
  have same := small _ time _ _ _ _ (g.edge time s.go) (g.edge time l) eq
  subst y
  have ⟨le,lt⟩ := g.compare time s.go l
  have := h.fifo _ _ s.go.cell.lo le l.cell.hi
  have := read a b ⟨x,rfl,s⟩; omega

include inside in
theorem Least.realizes (h : Profile D f) : Realizes D (emit D M G f) f := by
  intro i lo hi
  have c := h.cell _ lo hi
  have path := g.path c
  refine (play.follows path.start ?_).trans path.finish
  intro s time
  have := path.motion s time
  unfold pulse
  by_cases go : G i (f i) (s+1) = G i (f i) s+1
  · rw [g.move small inside h time ⟨c,rfl,go⟩,if_pos rfl]; exact go
  have wait : G i (f i) (s+1) = G i (f i) s := by omega
  rw [g.stay small M h time ⟨c,rfl,wait⟩,if_neg (by decide)]; exact wait

omit g small in
theorem Ready.feasible (h : Ready L M) : Feasible L M := by
  obtain ⟨c,base,runs⟩ := h; obtain ⟨G,g⟩ := runs.least
  intro f prof
  exact ⟨_,g.legal (cut.inside L M c) base.valid.total f,
    g.realizes base.narrow (cut.inside L M c) prof⟩

omit g small in
theorem feasible_iff : Feasible L M ↔ Tested L M := by
  exact ⟨Feasible.tested,fun h => h.ready.feasible⟩

omit g small in
theorem ready_iff : Feasible L M ↔ Ready L M := by
  exact ⟨fun h => h.tested.ready,Ready.feasible⟩

end Pinwheel.Collective.Planar
