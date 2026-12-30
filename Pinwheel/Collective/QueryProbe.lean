import Pinwheel.Collective.QueryChart

/-! Distinguish a single demand or approval by changing the probe at just
one row. The two subjects need not start with the same live set. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}

def Same (x y : Chart f k m) := ∀ z, answer (meet x z) = answer (meet y z)

def probe (f : Rows n → A) (p : Rows n) (i : Fin n) (b : Fin k) (d : Prop)
    (g : Fin m → Prop) :=
  trim f (fun j c => p j ∨ (j = i ∧ c = b ∧ d)) (fun j _ a => j = i ∧ g a)

def effect (x : Chart f k m) (i : Fin n) (b : Fin k) (d : Prop) (g : Fin m → Prop) :=
  x.ask i b ∧ d ∧ ∀ a, ¬ (x.grant i b a ∧ g a)

def line (p : Rows n) (i : Fin n) (act : Prop) : Rows n :=
  fun j => p j ∨ (j = i ∧ act)

variable {d e : Prop} {g h : Fin m → Prop}

theorem scan (off : ¬p i) : answer (meet x (probe f p i b d g)) =
    f (line (cap p (live x.ask)) i (effect x i b d g)) := by
  rw [probe,against]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j; simp [failed,effect,line,cap,off,and_assoc]; grind
  simp [failed,line,cap,live,eq]
  grind

theorem line.hit (sub : Sub p s) (yes : d) : line (cap p s) i d = flipAt p i := by
  funext j
  have := sub j
  unfold line cap flipAt
  grind

theorem line.miss (sub : Sub p s) (no : ¬d) : line (cap p s) i d = p := by
  funext j
  have := sub j
  unfold line cap
  grind

theorem Same.change (same : Same x y) (on : effect x i b d g) (off : ¬effect x i b e h) :
    Query.effect y i b d g ≠ Query.effect y i b e h := by
  intro eq
  obtain ⟨p,sub,no,diff⟩ := (x.relevant on.1).witness
  have u := same (probe f p i b d g)
  have v := same (probe f p i b e h)
  rw [scan no,scan no,line.hit sub on,eq] at u
  rw [scan no,scan no,line.miss sub off] at v
  exact diff (u.trans v.symm)

theorem Same.below (same : Same x y) : Query.below x y := by
  constructor
  · intro i b ask
    have start : effect x i b True (fun _ => False) := ⟨ask,trivial,fun _ h => h.2⟩
    have stop : ¬effect x i b False (fun _ => False) := fun v => v.2.1
    have diff := same.change start stop
    apply byContradiction
    intro no
    exact diff (by simp [effect,no])
  intro i b a grant
  have start : effect x i b True (fun _ => False) := ⟨x.includes grant,trivial,fun _ h => h.2⟩
  have stop : ¬effect x i b True (fun c => c = a) := fun v => v.2.2 a ⟨grant,rfl⟩
  have diff := same.change start stop
  apply byContradiction
  intro no
  apply diff
  unfold effect
  grind

theorem Same.eq (same : Same x y) : x = y := by
  exact same.below.anti (Same.below fun z => (same z).symm)

theorem quotient (f : Rows n → A) (d e : Demand n k) (u v : Offers n k m) :
    trim f d u = trim f e v ↔ ∀ (t : Demand n k) (w : Offers n k m),
      f (failed (fun i b => d i b ∧ t i b) (fun i b a => u i b a ∧ w i b a)) =
      f (failed (fun i b => e i b ∧ t i b) (fun i b a => v i b a ∧ w i b a)) := by
  have obs (d : Demand n k) (u : Offers n k m) (t : Demand n k) (w : Offers n k m) :
      answer (meet (trim f d u) (trim f t w)) =
      f (failed (fun i b => d i b ∧ t i b) (fun i b a => u i b a ∧ w i b a)) := by
    rw [trim.pool,trim.answer]
  constructor
  · intro eq t w
    exact (obs d u t w).symm.trans (eq.symm ▸ obs e v t w)
  intro all
  apply Same.eq
  intro z
  rw [← trim.back z,obs,obs]
  exact all _ _

end Pinwheel.Collective.Query
