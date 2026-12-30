import Pinwheel.Collective.QuerySupport
import Pinwheel.Collective.PoolingLaw

/-! A summary stores ordinary demand and approvals only on rows that can
still change the answer. No algebraic assumptions on the output. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}

def live (d : Demand n k) : Rows n := fun i => ∃ b, d i b

def failed (d : Demand n k) (u : Offers n k m) : Rows n :=
  fun i => ∃ b, d i b ∧ ∀ a, ¬u i b a

structure Chart (f : Rows n → A) (k m : Nat) where
  ask : Demand n k
  grant : Offers n k m
  includes : ∀ ⦃i b a⦄, grant i b a → ask i b
  relevant : ∀ ⦃i b⦄, ask i b → matters f (live ask) i

def trim (f : Rows n → A) (d : Demand n k) (u : Offers n k m) : Chart f k m :=
  ⟨fun i b => matters f (live d) i ∧ d i b,
   fun i b a => matters f (live d) i ∧ d i b ∧ u i b a,
   fun _ _ _ h => ⟨h.1,h.2.1⟩,
   fun i _ h => matters.mono f (fun _ y =>
     let ⟨c,w⟩ := y.on
     ⟨c,y,w⟩) i h.1.still⟩

def below (x y : Chart f k m) :=
  (∀ i b, x.ask i b → y.ask i b) ∧ (∀ i b a, x.grant i b a → y.grant i b a)

def meet (x y : Chart f k m) :=
  trim f (fun i b => x.ask i b ∧ y.ask i b)
    (fun i b a => x.grant i b a ∧ y.grant i b a)

def answer (x : Chart f k m) := f (failed x.ask x.grant)

variable {x y z : Chart f k m}

theorem below.refl (x : Chart f k m) : below x x := by
  exact ⟨fun _ _ h => h,fun _ _ _ h => h⟩

theorem below.trans (p : below x y) (q : below y z) : below x z := by
  exact ⟨fun i b h => q.1 _ _ (p.1 i b h),fun i b a h => q.2 _ _ _ (p.2 i b a h)⟩

theorem below.anti (p : below x y) (q : below y x) : x = y := by
  have d : x.ask = y.ask := funext fun i => funext fun b => propext ⟨p.1 i b,q.1 i b⟩
  have u : x.grant = y.grant := funext fun i => funext fun b => funext fun a =>
    propext ⟨p.2 i b a,q.2 i b a⟩
  cases x; cases y; cases d; cases u; rfl

theorem trim.bound (d : Demand n k) (u : Offers n k m) :
    below x (trim f d u) ↔ (∀ i b, x.ask i b → d i b) ∧ (∀ i b a, x.grant i b a → u i b a) := by
  constructor
  · exact fun h => ⟨fun i b v => (h.1 i b v).2,fun i b a v => (h.2 i b a v).2.2⟩
  rintro ⟨sub,yes⟩
  have l : Sub (live x.ask) (live d) := by
    rintro j ⟨c,h⟩
    exact ⟨c,sub j c h⟩
  have keep := matters.mono f l
  exact ⟨fun i b v => ⟨keep i (x.relevant v),sub i b v⟩,
    fun i b a v => ⟨keep i (x.relevant (x.includes v)),sub i b (x.includes v),yes i b a v⟩⟩

theorem meet.glb : below z (meet x y) ↔ below z x ∧ below z y := by
  rw [meet,trim.bound]
  simp only [below,forall_and]
  grind

theorem trim.answer (f : Rows n → A) (d : Demand n k) (u : Offers n k m) :
    Query.answer (trim f d u) = f (failed d u) := by
  apply matters.determine (s := live d)
  · rintro i ⟨c,p,_⟩; exact ⟨c,p.2⟩
  · rintro i ⟨c,p,_⟩; exact ⟨c,p⟩
  intro i keep
  constructor
  · rintro ⟨c,p,no⟩
    exact ⟨c,p.2,fun a h => no a ⟨p.1,p.2,h⟩⟩
  rintro ⟨c,p,no⟩
  exact ⟨c,⟨keep,p⟩,fun a h => no a h.2.2⟩

theorem trim.back (x : Chart f k m) : trim f x.ask x.grant = x := by
  apply below.anti
  · exact ⟨fun _ _ h => h.2,fun _ _ _ h => h.2.2⟩
  exact (trim.bound _ _).mpr (below.refl _)

theorem trim.pool (d e : Demand n k) (u v : Offers n k m) :
    meet (trim f d u) (trim f e v) = trim f (fun i b => d i b ∧ e i b)
      (fun i b a => u i b a ∧ v i b a) := by
  have eq (x : Chart f k m) : below x (meet (trim f d u) (trim f e v)) ↔
      below x (trim f (fun i b => d i b ∧ e i b) (fun i b a => u i b a ∧ v i b a)) := by
    rw [meet.glb,trim.bound,trim.bound,trim.bound]
    simp only [forall_and]
    grind
  exact below.anti ((eq _).mp (below.refl _)) ((eq _).mpr (below.refl _))

theorem against (x : Chart f k m) (d : Demand n k) (u : Offers n k m) :
    answer (meet x (trim f d u)) =
      f (failed (fun i b => x.ask i b ∧ d i b) (fun i b a => x.grant i b a ∧ u i b a)) := by
  conv => lhs; arg 1; arg 1; rw [← trim.back x]
  rw [trim.pool,trim.answer]

theorem meet.left (x y : Chart f k m) : below (meet x y) x := by
  exact (meet.glb.mp (below.refl _)).1

theorem meet.right (x y : Chart f k m) : below (meet x y) y := by
  exact (meet.glb.mp (below.refl _)).2

end Pinwheel.Collective.Query
