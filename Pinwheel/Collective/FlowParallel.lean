import Pinwheel.Collective.FlowPort

/-! A partial product with pairwise obstructions. A joint forced vote can hide marker choices. -/
namespace Pinwheel.Collective.Flow.Share

open Level

variable {X : Type} {p q r : Port} {k : Bool} {P : X → Port}

def Sound (p : Port) := p.Good ∧ Interval p.allow

def Arrange (P : X → Port) (k : Bool) :=
  (∀ i j, i ≠ j → (P i).may → (P j).allow answer) ∧
  ((∀ i, (P i).silent) → ∀ i, (P i).allow (signal false k))

def unit : Port := ⟨False,True,fun _ => True⟩

theorem unit_sound : Sound unit := by
  exact ⟨⟨.inr trivial,fun _ _ => trivial,false,trivial⟩,fun _ _ => trivial⟩

theorem unit_compatible (a : Sound p) : Compatible p unit := by
  obtain ⟨j,h⟩ := a.1.2.2
  exact ⟨j,⟨False.elim,fun _ => h⟩,fun _ => trivial,fun _ => trivial⟩

theorem unit_right (a : Sound p) : parallel p unit = p := by
  apply port_eq <;> simp [parallel,unit]
  grind [Sound,Port.Good]

theorem repeatable (a : Sound p) :
    Compatible p p ↔ (p.may → p.allow answer) := by
  rw [common a.1 a.1]
  obtain ⟨j,h⟩ := a.1.2.2
  exact ⟨fun x => x.1,fun x => ⟨x,x,j,h,h⟩⟩

theorem twice (a : Sound p) : parallel p p = p := by
  apply port_eq <;> simp [parallel]
  grind [Sound,Port.Good]

theorem combine (a : Sound p) (b : Sound q) (h : Compatible p q) : Sound (parallel p q) := by
  obtain ⟨j,h⟩ := h
  refine ⟨h.combine a.1 b.1,?_⟩
  exact fun x y u v => ⟨a.2 (x u v).1 (y u v).1,b.2 (x u v).2 (y u v).2⟩

theorem can_renew (a : Sound p) (h : p.allow answer) : p.allow renew := by
  obtain ⟨j,e⟩ := a.1.2.2
  cases j
  · exact a.2 e h
  exact e

theorem agree (h : ∀ i j : X, ∃ k, (P i).allow (signal false k) ∧ (P j).allow (signal false k)) :
    ∃ k, ∀ i, (P i).allow (signal false k) := by
  by_cases a : ∀ i, (P i).allow (signal false false)
  · exact ⟨false,a⟩
  obtain ⟨i,e⟩ := Classical.not_forall.mp a
  refine ⟨true,fun j => ?_⟩
  obtain ⟨k,x,y⟩ := h i j
  cases k
  · exact False.elim (e x)
  exact y

theorem all_pairs (a : ∀ i, Sound (P i)) :
    (∃ k, Arrange P k) ↔ ∀ i j, i ≠ j → Compatible (P i) (P j) := by
  constructor
  · rintro ⟨k,h,z⟩ i j ne
    refine (common (a i).1 (a j).1).mpr ⟨h i j ne,h j i ne.symm,?_⟩
    by_cases d : ∀ x, (P x).silent
    · exact ⟨k,z d i,z d j⟩
    obtain ⟨x,e⟩ := Classical.not_forall.mp d
    have b : ∀ t, (P t).allow renew := by
      intro t
      by_cases f : x = t
      · subst t; exact (a x).1.2.1 e _
      exact can_renew (a t) (h x t f ((a x).1.1.resolve_right e))
    exact ⟨true,b i,b j⟩
  intro h
  have ok := fun i j ne => (common (a i).1 (a j).1).mp (h i j ne)
  have e : ∃ k, ∀ i, (P i).allow (signal false k) := by
    apply agree
    intro i j
    by_cases d : i = j
    · subst j; exact (a i).1.2.2.imp fun _ y => ⟨y,y⟩
    exact (ok i j d).2.2
  obtain ⟨k,e⟩ := e
  exact ⟨k,(fun i j ne => (ok i j ne).1),fun _ => e⟩

theorem extend (a : Sound p) (b : Sound q) (c : Sound r) (h : Compatible p q) :
    Compatible (parallel p q) r ↔ Compatible p r ∧ Compatible q r := by
  rw [common (combine a b h).1 c.1,common a.1 c.1,common b.1 c.1]
  rw [common a.1 b.1] at h
  have x := can_renew a
  have y := can_renew b
  have z := can_renew c
  simp [parallel,Bool.exists_bool,signal] at h ⊢
  grind [Sound,Port.Good]

theorem domain (a : Sound p) (b : Sound q) (c : Sound r) :
    (Compatible p q ∧ Compatible (parallel p q) r) ↔
    (Compatible q r ∧ Compatible p (parallel q r)) := by
  have flip : ∀ u v, Compatible u v ↔ Compatible v u := fun _ _ =>
    ⟨fun e => e.imp fun _ f => f.flip,fun e => e.imp fun _ f => f.flip⟩
  rw [flip p (parallel q r)]
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨i,j⟩ := (extend a b c u).mp v
    exact ⟨j,(extend b c a j).mpr ⟨(flip _ _).mp u,(flip _ _).mp i⟩⟩
  rintro ⟨u,v⟩
  obtain ⟨i,j⟩ := (extend b c a u).mp v
  have k := (flip _ _).mp i
  exact ⟨k,(extend a b c k).mpr ⟨(flip _ _).mp j,u⟩⟩

end Pinwheel.Collective.Flow.Share
