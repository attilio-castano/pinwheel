import Pinwheel.Collective.PlanarWheel

/-! Cut the cylinder along the trace of any identity word. -/
namespace Pinwheel.Collective.Planar

open Synthesis

def raw (L : Layout) (M : Mask) : Grid :=
  ⟨L, fun t x y => M t (x%L.k) (decide (x < y))⟩

def ref (L : Layout) (c : Word) (i : Int) := play L.k c (L.P i)

def cut (L : Layout) (M : Mask) (c : Word) : Grid :=
  ⟨L, fun t x y => (raw L M).edge t x y ∧
    ref L c 0 t ≤ x ∧ x ≤ ref L c (L.h-1) t⟩

/-- No two physical visits one or more turns apart. -/
def Narrow (D : Grid) :=
  ∀ t, t < D.n → ∀ x y u v, D.edge t x u → D.edge t y v → x%D.k = y%D.k → x = y

def Inside (D : Grid) (M : Mask) :=
  ∀ t, t < D.n → ∀ x y, D.edge t x y → M t (x%D.k) (decide (x < y))

structure Reference (L : Layout) (M : Mask) (c : Word) : Prop where
  valid : Legal L M c
  works : Realizes L c id

variable {D : Grid} {p q r : Track} {G : Paths} {i j b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

theorem Legal.path (a : Legal L M w) (r : Realizes L w f)
    (lo : 0 ≤ i) (hi : i < L.h) (eq : f i = j) :
    Path (raw L M) i j (ref L w i) := by
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · intro t _; unfold ref; rw [play.next]; exact pulse.move _ _ _ _
  · intro t time
    change M t (ref L w i t%L.k) (decide (ref L w i t < ref L w i (t+1)))
    have := a t time (ref L w i t)
    change M t (play L.k w (L.P i) t%L.k) (w t (play L.k w (L.P i) t%L.k)) at this
    unfold ref; rw [play.next]; unfold pulse; split
    · rename_i h; rw [decide_eq_true (by omega)]; rwa [h] at this
    rename_i h; rw [decide_eq_false (by omega)]; rwa [Bool.not_eq_true _ |>.mp h] at this
  exact (r i lo hi).trans (congrArg L.Q eq)

theorem cut.inside (L M c) : Inside (cut L M c) M := by
  exact fun _ _ _ _ e => e.1

theorem Reference.narrow (a : Reference L M c) : Narrow (cut L M c) := by
  intro t time x y u v l r same
  have endAt : ref L c (L.h-1) t < ref L c 0 t + L.k := a.works.seam (by exact Nat.le_of_lt time)
  have ⟨a,b⟩ := l.2; have ⟨e,f⟩ := r.2
  change x%L.k = y%L.k at same
  rcases Int.lt_trichotomy x y with lt|eq|gt
  · exact (Front.apart lt (by omega : y < x+L.k) same).elim
  · exact eq
  exact (Front.apart gt (by omega : x < y+L.k) same.symm).elim

theorem Reference.sorted (a : Reference L M c) (lo : 0 ≤ i) (hi : j < L.h) (lt : i < j)
    (time : t ≤ L.n) : ref L c i t < ref L c j t := by
  exact a.works.order lo (by omega) (by omega) hi lt time

theorem Reference.path (a : Reference L M c) (lo : 0 ≤ i) (hi : i < L.h) :
    Path (raw L M) i i (ref L c i) := by
  exact a.valid.path a.works lo hi rfl

def clip (L : Layout) (c : Word) (i j : Int) (p : Track) (t : Nat) :=
  min (max (p t) (ref L c i t)) (ref L c j t)

variable (a : Reference L M c)
include a

theorem Reference.le (lo : 0 ≤ i) (hi : j < L.h) (le : i ≤ j)
    (time : t ≤ L.n) : ref L c i t ≤ ref L c j t := by
  by_cases eq : i = j
  · subst i; exact Int.le_refl _
  exact Int.le_of_lt (a.sorted lo hi (by omega) time)

theorem Reference.clipped (e : Cell L i j) (h : Path (raw L M) i j p) :
    Path (cut L M c) i j (clip L c i j p) := by
  have lo := e.lo; have le := e.le; have hi := e.top
  have u := a.path e.lo e.hi; have v := a.path (by omega) e.top
  have up := h.max u (Int.le_refl _) le
  have valid : Path (raw L M) i j (Planar.clip L c i j p) :=
    up.min v le (Int.le_refl _)
  refine ⟨⟨valid.motion,?_⟩,valid.start,valid.finish⟩
  intro t time
  have early : t ≤ L.n := Nat.le_of_lt time
  have := a.le (by omega : 0 ≤ (0:Int)) hi (by omega) early
  have := a.le (by omega : 0 ≤ (0:Int)) e.hi lo early
  have := a.le (by omega : 0 ≤ j) (by omega : L.h-1 < L.h) (by omega) early
  refine ⟨valid.allowed t time,?_⟩; unfold Planar.clip; omega

theorem Reference.separate (e : Cell L i j) (s : Cell L u v)
    (start : i < u) (last : j < v) (lt : Below (raw L M) p q) :
    Below (cut L M c) (clip L c i j p) (clip L c u v q) := by
  intro t time
  have early : t ≤ L.n := time
  have := a.sorted e.lo s.hi start early
  have := a.sorted (by have := e.lo; have := e.le; omega) s.top last early
  have := lt t time; unfold Planar.clip; omega

end Pinwheel.Collective.Planar
