import Pinwheel.Collective.PoolingEmbed

/-! A private table with approvals ignored on waived requirements.
One all-waived window absorbs the entire input into bottom. -/
namespace Pinwheel.Collective.Pooling

open Classical

variable {I : Type} {n k m t r : Nat}

abbrev Demand (n k : Nat) := Fin n → Fin k → Prop
abbrev Offers (n k m : Nat) := Fin n → Fin k → Fin m → Prop

def Active (d : Demand n k) := ∀ i, ∃ b, d i b

structure Plan (n k m : Nat) where
  ask : Demand n k
  grant : Offers n k m
  includes : ∀ ⦃i b a⦄, grant i b a → ask i b
  live : ∀ ⦃i b⦄, ask i b → Active ask

def tidy (d : Demand n k) (u : Offers n k m) : Plan n k m :=
  ⟨fun i b => Active d ∧ d i b,fun i b a => Active d ∧ d i b ∧ u i b a,
   fun _ _ _ h => ⟨h.1,h.2.1⟩,fun _ _ h i =>
     let ⟨b,inRow⟩ := h.1 i
     ⟨b,h.1,inRow⟩⟩

def incl (x y : Plan n k m) :=
  (∀ i b, x.ask i b → y.ask i b) ∧ (∀ i b a, x.grant i b a → y.grant i b a)

def common (x y : Plan n k m) : Plan n k m :=
  tidy (fun i b => x.ask i b ∧ y.ask i b)
    (fun i b a => x.grant i b a ∧ y.grant i b a)

def accepts (x : Plan n k m) := ∃ i, ∀ b, x.ask i b → ∃ a, x.grant i b a

def good (d : Demand n k) (u : Offers n k m) := ∃ i, ∀ b, d i b → ∃ a, u i b a

variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}

theorem incl.refl (x : Plan n k m) : incl x x := by
  exact ⟨fun _ _ h => h,fun _ _ _ h => h⟩

theorem incl.trans (p : incl x y) (q : incl y z) : incl x z := by
  exact ⟨fun i b h => q.1 _ _ (p.1 i b h),fun i b a h => q.2 _ _ _ (p.2 i b a h)⟩

theorem incl.anti (p : incl x y) (q : incl y x) : x = y := by
  have d : x.ask = y.ask := funext fun i => funext fun b => propext ⟨p.1 i b,q.1 i b⟩
  have u : x.grant = y.grant := funext fun i => funext fun b => funext fun a =>
    propext ⟨p.2 i b a,q.2 i b a⟩
  cases x; cases y; cases d; cases u; rfl

theorem tidy.bound (d : Demand n k) (u : Offers n k m) :
    incl x (tidy d u) ↔ (∀ i b, x.ask i b → d i b) ∧ (∀ i b a, x.grant i b a → u i b a) := by
  constructor
  · exact fun h => ⟨fun i b v => (h.1 i b v).2,fun i b a v => (h.2 i b a v).2.2⟩
  rintro ⟨sub,yes⟩
  have live (i b) (on : x.ask i b) : Active d := by
    intro j; obtain ⟨w,h⟩ := x.live on j; exact ⟨w,sub j w h⟩
  exact ⟨fun i b v => ⟨live i b v,sub i b v⟩,
    fun i b a v => ⟨live i b (x.includes v),sub i b (x.includes v),yes i b a v⟩⟩

theorem common.glb : incl z (common x y) ↔ incl z x ∧ incl z y := by
  rw [common,tidy.bound]
  simp only [incl,forall_and]
  grind

theorem tidy.accepts (d : Demand n k) (u : Offers n k m) :
    Pooling.accepts (tidy d u) ↔ good d u := by
  constructor
  · rintro ⟨i,sol⟩
    by_cases yes : Active d
    · exact ⟨i,fun b on => let ⟨a,h⟩ := sol b ⟨yes,on⟩; ⟨a,h.2.2⟩⟩
    obtain ⟨j,no⟩ := not_forall.mp yes
    exact ⟨j,fun b on => False.elim (no ⟨b,on⟩)⟩
  rintro ⟨i,sol⟩
  exact ⟨i,fun b on => let ⟨a,h⟩ := sol b on.2; ⟨a,on.1,on.2,h⟩⟩

theorem tidy.back (x : Plan n k m) : tidy x.ask x.grant = x := by
  apply incl.anti
  · exact ⟨fun _ _ h => h.2,fun _ _ _ h => h.2.2⟩
  exact (tidy.bound _ _).mpr (incl.refl _)

theorem tidy.combine (d e : Demand n k) (u v : Offers n k m) :
    common (tidy d u) (tidy e v) = tidy (fun i b => d i b ∧ e i b)
      (fun i b a => u i b a ∧ v i b a) := by
  have eq (x : Plan n k m) : incl x (common (tidy d u) (tidy e v)) ↔
      incl x (tidy (fun i b => d i b ∧ e i b) (fun i b a => u i b a ∧ v i b a)) := by
    rw [common.glb,tidy.bound,tidy.bound,tidy.bound]
    simp only [forall_and]
    grind
  exact incl.anti ((eq _).mp (incl.refl _)) ((eq _).mpr (incl.refl _))

theorem against (x : Plan n k m) (d : Demand n k) (u : Offers n k m) :
    accepts (common x (tidy d u)) ↔
      ∃ i, ∀ b, x.ask i b ∧ d i b → ∃ a, x.grant i b a ∧ u i b a := by
  conv => lhs; arg 1; arg 1; rw [←tidy.back x]
  rw [tidy.combine,tidy.accepts]
  rfl

end Pinwheel.Collective.Pooling
