import Pinwheel.Collective.QueryDecoded

/-! An elementary test chooses one demand in each row of a support. It may
also require just one approval, on one of the support's private rows. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}

structure Term (f : Rows n → A) (k m : Nat) where
  form : Chart f k m
  support : Support f (live form.ask)
  path : ∀ ⦃i b c⦄, form.ask i b → form.ask i c → b = c
  label : ∀ ⦃i b a⦄, form.grant i b a → Private f (live form.ask) i
  single : ∀ ⦃i j b c a v⦄, form.grant i b a → form.grant j c v → i = j ∧ a = v

def Marked (u : Term f k m) := ∃ i b a, u.form.grant i b a

abbrev Spike (f : Rows n → A) (k m : Nat) := {u : Term f k m // Marked u}

def bare (u : Term f k m) : Chart f k m :=
  ⟨u.form.ask,fun _ _ _ => False,fun _ _ _ h => h.elim,fun _ _ h => u.form.relevant h⟩

def prior (u : Term f k m) : Chart f k m :=
  trim f (fun i b => u.form.ask i b ∧ (Marked u ∨ ¬Private f (live u.form.ask) i))
    (fun _ _ _ => False)

variable {u v : Term f k m}

theorem Term.eq (eq : u.form = v.form) : u = v := by
  cases u; cases v; cases eq; rfl

theorem bare.below (u : Term f k m) : Query.below (bare u) u.form := by
  exact ⟨fun _ _ h => h,fun _ _ _ h => False.elim h⟩

theorem Term.hold (sub : below x u.form) (atRow : Private f (live u.form.ask) i)
    (ask : x.ask i b) : below (bare u) x := by
  have small : Sub (live x.ask) (live u.form.ask) := by
    rintro j ⟨c,h⟩
    exact ⟨c,sub.1 j c h⟩
  have eq := atRow.2 _ small (x.relevant ask)
  refine ⟨?_,fun _ _ _ h => False.elim h⟩
  intro j c yes
  obtain ⟨d,h⟩ := (show live x.ask j from eq.symm ▸ (show live u.form.ask j from ⟨c,yes⟩))
  exact u.path (sub.1 j d h) yes ▸ h

theorem Term.kept (sub : below x u.form) (grant : x.grant i b a) : u.form = x := by
  have seen := sub.2 _ _ _ grant
  have low := hold sub (u.label seen) (x.includes grant)
  apply below.anti _ sub
  refine ⟨low.1,?_⟩
  intro j c q h
  obtain ⟨rfl,rfl⟩ := u.single seen h
  exact u.path (u.form.includes seen) (u.form.includes h) ▸ grant

theorem Term.cover (sub : below x u.form) (ne : u.form ≠ x) : below x (prior u) := by
  rw [prior,trim.bound]
  have off : ∀ i b a, x.grant i b a → False := fun _ _ _ h => ne (kept sub h)
  refine ⟨?_,off⟩
  intro i b yes
  refine ⟨sub.1 i b yes,?_⟩
  apply or_iff_not_imp_left.mpr
  intro no hit
  have low := hold sub hit yes
  exact ne (below.anti ⟨low.1,fun j c a g => False.elim (no ⟨j,c,a,g⟩)⟩ sub)

theorem prior.strict (u : Term f k m) : ¬below u.form (prior u) := by
  rw [prior,trim.bound]
  intro under
  obtain ⟨j,on⟩ := u.support
  obtain ⟨c,d⟩ := on.1.on
  obtain ⟨i,b,a,g⟩ := (under.1 j c d).2.resolve_right (not_not.mpr on)
  exact under.2 i b a g

end Pinwheel.Collective.Query
