import Pinwheel.Collective.QueryPath

/-! One binary wire per elementary test, or one three-level wire per marked
test. This realizes the lower bounds with no global recoding. -/
namespace Pinwheel.Collective.Query

open Classical Pooling Crossing

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Term f k m}
variable {e : Chart f k m → I → Nat} {r t : Nat} {l : I}

noncomputable def check (x : Chart f k m) (u : Term f k m) := bit (below u.form x)

noncomputable def bundle (x : Chart f k m) (u : Spike f k m) :=
  level (below (bare u.val) x) (below u.val.form x)

theorem check.pool : Shared (check (f := f) (k := k) (m := m)) := by
  intro x y l
  simp only [check,meet.glb,bit]
  split <;> split <;> grind

theorem check.embed (pos : 0 < m) : Embeds (check (f := f) (k := k) (m := m)) below := by
  intro x y
  constructor
  · exact fun sub v => bit.le.mpr (fun h => h.trans sub)
  intro all
  exact stamp.order pos (fun v => bit.le.mp (all (strip v.val))) (fun v => bit.le.mp (all v.val))

theorem bundle.pool : Shared (bundle (f := f) (k := k) (m := m)) := by
  intro x y l
  simp only [bundle,meet.glb]
  exact pile (fun h => (bare.below _).trans h) (fun h => (bare.below _).trans h)

theorem bundle.embed (pos : 0 < m) : Embeds (bundle (f := f) (k := k) (m := m)) below := by
  intro x y
  constructor
  · exact fun sub v => level.le (fun h => h.trans sub) (fun h => h.trans sub)
  intro all
  exact stamp.order pos (fun v => level.pass (all v) (fun h => (bare.below _).trans h))
    (fun v => level.top (all v))

theorem plainCost (pos : 0 < m) (number : Whole (Term f k m) t) :
    Budget f k m 2 r true ↔ t ≤ r := by
  refine ⟨fun use => use.bits number,?_⟩
  intro room
  refine ⟨_,check,fit number room,?_,enough (check.embed pos),fun _ => check.pool⟩
  intro x v
  unfold check bit
  split <;> decide

theorem timedCost {s : Nat} (pos : 0 < m) (tall : 3 ≤ t) (number : Whole (Spike f k m) s) :
    Budget f k m t r true ↔ s ≤ r := by
  refine ⟨fun use => use.pulses number,?_⟩
  intro room
  refine ⟨_,bundle,fit number room,?_,enough (bundle.embed pos),fun _ => bundle.pool⟩
  exact fun _ _ => Nat.lt_of_lt_of_le (level.bound _ _) tall

end Pinwheel.Collective.Query
