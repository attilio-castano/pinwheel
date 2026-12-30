import Pinwheel.Collective.PlanarTests

/-! Compile one decision per physical residue and date, respecting forced polarities. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

def AtGate (D : Grid) (G : Paths) (t : Nat) (r i j : Int) :=
  ∃ x, x%D.k = r ∧ Gate D G t x i j

def Waiter (D : Grid) (G : Paths) (t : Nat) (r : Int) :=
  ∃ x i j, x%D.k = r ∧ Visit D G t x x i j

def Available (D : Grid) (M : Mask) (G : Paths) (t : Nat) (r : Int) :=
  M t r true ∧ (Waiter D G t r → ∃ i j, AtGate D G t r i j)

open Classical in
noncomputable def emit (D : Grid) (M : Mask) (G : Paths) (f : Map) : Word :=
  fun t r => decide (Available D M G t r ∧ ∀ i j, AtGate D G t r i j → j ≤ f i)

theorem emit.read (D M G f t r) :
    emit D M G f t r = true ↔ Available D M G t r ∧ ∀ i j, AtGate D G t r i j → j ≤ f i := by
  simp only [emit,decide_eq_true_eq]

variable (g : Least D G)
include g

theorem Least.edge (time : t < D.n) (l : Visit D G t x y i j) : D.edge t x y := by
  rw [← l.atX,← l.atY]; exact (g.path l.cell).allowed t time

theorem Least.allow (inside : Inside D M) (time : t < D.n) (l : Visit D G t x (x+1) i j) :
    M t (x%D.k) true := by
  have e := inside _ time _ _ (g.edge time l)
  rwa [decide_eq_true (by omega)] at e

theorem Least.deny (inside : Inside D M) (time : t < D.n) (l : Visit D G t x x i j) :
    M t (x%D.k) false := by
  have e := inside _ time _ _ (g.edge time l)
  rwa [decide_eq_false (by omega)] at e

theorem Least.legal (inside : Inside D M) (total : Total D M) (f) :
    Legal D M (emit D M G f) := by
  intro t time x
  by_cases yes : emit D M G f t (x%D.k) = true
  · rw [yes]; exact ((emit.read _ _ _ _ _ _).mp yes).1.1
  rw [Bool.not_eq_true _ |>.mp yes]
  apply Classical.byContradiction; intro bad
  have ok : M t (x%D.k) true := by
    obtain ⟨b,h⟩ := total _ time x
    cases b
    · exact (bad h).elim
    exact h
  have none : ¬ Waiter D G t (x%D.k) := by
    rintro ⟨y,i,j,eq,w⟩
    have := g.deny inside time w; rw [eq] at this; exact bad this
  apply yes; rw [emit.read]
  refine ⟨⟨ok,fun h => (none h).elim⟩,?_⟩
  rintro i j ⟨y,eq,h⟩
  exact (none ⟨_,_,_,eq,h.wait⟩).elim

theorem Least.available (narrow : Narrow D) (inside : Inside D M)
    (time : t < D.n) (l : Visit D G t x (x+1) i j) :
    Available D M G t (x%D.k) := by
  refine ⟨g.allow inside time l,?_⟩
  rintro ⟨y,u,v,eq,w⟩
  have same := narrow _ time _ _ _ _ (g.edge time w) (g.edge time l) eq
  subst y
  obtain ⟨a,b,gat⟩ := g.gate time l w
  exact ⟨a,b,x,rfl,gat⟩

end Pinwheel.Collective.Planar
