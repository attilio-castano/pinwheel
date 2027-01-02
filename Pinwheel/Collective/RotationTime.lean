import Pinwheel.Collective.RotationModel

/-! The first delivery time on singleton inputs exposes a strict
precedence constraint unless a hidden bit tells two histories apart. -/
namespace Pinwheel.Collective.Rotation

open Concept Classical

variable {V M G : Type} {h j k n s b : Nat}
variable {a : V → V} {u : History V M} {x y : Subset V} {v w : V}
    {t : V → Nat} {m : M}

structure Dates (a : V → V) (u : History V M) (h : Nat) (t : V → Nat) : Prop where
  positive : ∀ v, 0 < t v
  fits : ∀ v, t v < h
  prior : ∀ v, ¬u (t v) (one v) (.inl (a v))
  arrive : ∀ v, u (t v+1) (one v) (.inl (a v))

def cut (a : V → V) (v : V) : Subset V := fun w => w ≠ v ∧ w ≠ a v

def Break (a : V → V) (t : V → Nat) (v : V) := t v ≤ t (a v)

def Mark (a : V → V) (u : History V M) (t : V → Nat) (v : V) (m : M) :=
  u (t v) (one v) (.inr m) ∧ ¬u (t v+1) (cut a v) (.inr m)

theorem rises {p : Nat → Prop} (a : ¬p 0) (b : p h) :
    ∃ i, i < h ∧ ¬p i ∧ p (i+1) := by
  induction h
  · exact False.elim (a b)
  rename_i j ih; by_cases earlier : p j
  · obtain ⟨i,lt,pair⟩ := ih earlier; exact ⟨_,by omega,pair⟩
  exact ⟨j,by omega,earlier,b⟩

theorem Cycles.dates (g : Cycles a) (p : Solves a u h) : ∃ t, Dates a u h t := by
  have each (v) : ∃ i, i < h ∧ ¬u i (one v) (.inl (a v)) ∧ u (i+1) (one v) (.inl (a v)) := by
    apply rises (p := fun i => u i (one v) (.inl (a v))) _ (p.travel v)
    obtain ⟨pad,eq⟩ := p.begin; rw [eq]; exact fun e => g.move v (Eq.symm e)
  obtain ⟨t,ok⟩ := Classical.axiomOfChoice each
  refine ⟨t,?_,fun i => (ok i).1,fun i => (ok i).2.1,fun i => (ok i).2.2⟩
  intro i; obtain ⟨lt,_,yes⟩ := ok i
  apply Nat.pos_of_ne_zero; intro zero; rw [zero] at yes
  exact g.first p (by omega) yes

theorem Cycles.omits (g : Cycles a) (p : Solves a u h) (le : j ≤ h) :
    ¬u j (cut a v) (.inl (a v)) := by
  intro reached; have output := (p.done _ _).mp (p.advance le (Nat.le_refl _) _ reached)
  rcases output with atV | ⟨w,present,eq⟩
  · exact atV.2 rfl
  exact present.1 (g.inj eq)

theorem Dates.split (d : Dates a u h t) (g : Cycles a) (p : Solves a u h)
    (on : u (t v+1) (cut a v) (.inl v)) : ∃ m, Mark a u t v m := by
  apply byContradiction; intro none
  have act := p.act (t v) (d.fits v)
  apply g.omits (v := v) p (d.fits v)
  refine act.2 (one v) (cut a v) ?_ _ (d.arrive v)
  rintro (w|m) yes
  · rcases p.limit (Nat.le_of_lt (d.fits v)) yes with rfl|eq
    · exact on
    subst w; exact False.elim (d.prior v yes)
  exact byContradiction fun absent => none ⟨m,yes,absent⟩

theorem Dates.mark (d : Dates a u h t) (g : Cycles a) (p : Solves a u h)
    (cost : Break a t v) : ∃ m, Mark a u t (a v) m := by
  apply d.split g p
  have sub : below (one v) (cut a (a v)) := by
    rintro _ rfl; exact ⟨Ne.symm (g.move v),Ne.symm (g.two v)⟩
  have lit := p.mono (d.fits v) sub _ (d.arrive v)
  exact p.advance (Nat.succ_le_succ cost) (d.fits (a v)) _ lit

end Pinwheel.Collective.Rotation
