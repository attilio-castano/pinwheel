import Pinwheel.Collective.PlanarCompiler

/-! Exactly the adjacent comparisons are variable. Every one consumes a distinct free slot. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}
variable {c : Word}

abbrev Threshold (L : Layout) :=
  {p : Int × Int // Cell L p.1 p.2 ∧ p.1 < p.2}

abbrev Free (L : Layout) (M : Mask) :=
  {s : Nat × Int // s.1 < L.n ∧ 0 ≤ s.2 ∧ s.2 < L.k ∧ M s.1 s.2 false ∧ M s.1 s.2 true}

def Varies (L : Layout) (code : Map → Word) (t : Nat) (x : Int) :=
  ∃ f h, Profile L f ∧ Profile L h ∧ code f t x ≠ code h t x

variable (g : Least D G) (small : Narrow D) (inside : Inside D M)
include g small

theorem Least.single (time : t < D.n) (l : AtGate D G t x i j) (r : AtGate D G t x a b) :
    i = a ∧ j = b := by
  obtain ⟨u,eq,h⟩ := l; obtain ⟨v,hit,m⟩ := r
  have same := small _ time _ _ _ _ (g.edge time h.go) (g.edge time m.go) (eq.trans hit.symm)
  subst v; exact g.label time h m

omit small in
theorem Least.once (time : t < D.n) (late : z < D.n) (l : AtGate D G t x i j)
    (r : AtGate D G z y i j) : t = z ∧ x = y := by
  obtain ⟨u,rfl,h⟩ := l; obtain ⟨v,rfl,m⟩ := r
  have ⟨eq,hit⟩ := g.site time late h m; rw [eq,hit]; exact ⟨rfl,rfl⟩

include inside in
theorem Least.read (time : t < D.n) (l : AtGate D G t x i j) (f) :
    emit D M G f t x = true ↔ j ≤ f i := by
  rw [emit.read]
  constructor
  · exact fun h => h.2 i j l
  intro le; refine ⟨?_,?_⟩
  · obtain ⟨u,rfl,h⟩ := l; exact g.available small inside time h.go
  intro a b r; obtain ⟨rfl,rfl⟩ := g.single small time l r; exact le

include inside in
theorem Least.varies (time : t < D.n) :
    Varies D (emit D M G) t x ↔ ∃ i j, AtGate D G t x i j := by
  constructor
  · rintro ⟨f,h,_,_,ne⟩
    apply Classical.byContradiction; intro none
    apply ne; rw [Bool.eq_iff_iff,emit.read,emit.read]
    have no (a b) (v : AtGate D G t x a b) : False := none ⟨a,b,v⟩
    exact ⟨fun ok => ⟨ok.1,fun a b v => (no a b v).elim⟩,
      fun ok => ⟨ok.1,fun a b v => (no a b v).elim⟩⟩
  rintro ⟨i,j,l⟩
  have ⟨hi,lt⟩ : j ≤ D.H i ∧ i < j := by
    obtain ⟨_,_,v⟩ := l; have := v.wait.cell.le; exact ⟨v.go.cell.reach,by omega⟩
  refine ⟨id,D.H,D.toLayout.neutral,D.toLayout.limit,?_⟩
  intro eq
  have := (g.read small inside time l id).mp (eq.trans ((g.read small inside time l D.H).mpr hi))
  simp only [id_eq] at this; omega

omit small in
include inside in
theorem Least.slot (e : Threshold D) :
    ∃ s : Free D M, AtGate D G s.val.1 s.val.2 e.val.1 e.val.2 := by
  obtain ⟨t,x,time,h⟩ := g.realize e.property.1 e.property.2
  have pos := D.toLayout.positive
  have lo := Int.emod_nonneg x (by omega : D.k ≠ 0); have hi := Int.emod_lt_of_pos x pos
  exact ⟨⟨(t,x%D.k),time,lo,hi,g.deny inside time h.wait,g.allow inside time h.go⟩,x,rfl,h⟩

include inside in
theorem Least.lower :
    ∃ f : Threshold D → Free D M, Function.Injective f ∧
      ∀ p, AtGate D G (f p).val.1 (f p).val.2 p.val.1 p.val.2 := by
  let f := fun p => Classical.choose (g.slot inside p)
  have hit (p) : AtGate D G (f p).val.1 (f p).val.2 p.val.1 p.val.2 :=
    Classical.choose_spec (g.slot inside p)
  refine ⟨f,?_,hit⟩
  intro a b eq
  have before := hit a; rw [eq] at before
  have h := g.single small (f b).property.1 before (hit b)
  exact Subtype.ext (Prod.ext h.1 h.2)

omit g small in
theorem Tested.lower (h : Tested L M) :
    ∃ f : Threshold L → Free L M, Function.Injective f := by
  obtain ⟨c,base,runs⟩ := h.ready; obtain ⟨G,g⟩ := runs.least
  obtain ⟨f,inj,_⟩ := g.lower base.narrow (cut.inside L M c)
  exact ⟨f,inj⟩

end Pinwheel.Collective.Planar
