import Std

/-! A finite transformation library. It suffices to exchange any
two points and to have one map that merges a pair and fixes the rest.
The construction extends the partial answer one point at a time. -/
namespace Pinwheel.Collective.Transform

variable {α : Type} [DecidableEq α]

def exchange (a b x : α) := if x = a then b else if x = b then a else x
def collapse (a b x : α) := if x = a then b else x

structure Closed (P : Nat → (α → α) → Prop) : Prop where
  nil : P 0 id
  join : ∀ {m n f g}, P m f → P n g → P (m+n) (g ∘ f)
  pad : ∀ {m n f}, P m f → m ≤ n → P n f

variable {P : Nat → (α → α) → Prop} {a b x y : α} {f g : α → α}
variable {i j k : Nat}

theorem inverse (a b : α) : Function.LeftInverse (exchange a b) (exchange a b) := by
  grind [Function.LeftInverse, exchange]

theorem exchange_comm (a b : α) : exchange a b = exchange b a := by
  grind [exchange]

theorem Closed.exchangeAt (h : Closed P) (pf : P i f) (pg : P k g)
    (back : Function.LeftInverse g f) (u : f x = a) (v : f y = b)
    (e : P j (exchange a b)) : P (i+j+k) (exchange x y) := by
  have inj := back.injective
  have eq : exchange x y = g ∘ exchange a b ∘ f := by
    grind [exchange, Function.LeftInverse, Function.Injective]
  rw [eq]
  exact h.join (h.join pf e) pg

theorem Closed.collapseAt (h : Closed P) (pf : P i f) (pg : P k g)
    (back : Function.LeftInverse g f) (u : f x = a) (v : f y = b)
    (e : P j (collapse a b)) : P (i+j+k) (collapse x y) := by
  have inj := back.injective
  have eq : collapse x y = g ∘ collapse a b ∘ f := by
    grind [collapse, Function.LeftInverse, Function.Injective]
  rw [eq]
  exact h.join (h.join pf e) pg

/-- A bipartition suffices. Swap into the other part, act, then
swap back. The two extra exchanges are only needed within a part. -/
theorem Closed.cross (h : Closed P) (side : α → Bool)
    (opposite : ∀ x, ∃ z, side x ≠ side z)
    (s : ∀ x y, side x ≠ side y → P i (exchange x y))
    (c : ∀ x y, side x ≠ side y → P j (collapse x y)) (x y : α) :
    P (i+i+i) (exchange x y) ∧ P (i+j+i) (collapse x y) := by
  by_cases different : side x ≠ side y
  · exact ⟨h.pad (s _ _ different) (by omega), h.pad (c _ _ different) (by omega)⟩
  by_cases eq : x = y
  · have p : exchange x y = id := by grind [exchange]
    have q : collapse x y = id := by grind [collapse]
    rw [p, q]
    exact ⟨h.pad h.nil (by omega), h.pad h.nil (by omega)⟩
  obtain ⟨z, hz⟩ := opposite y
  have u : exchange y z x = x := by grind [exchange]
  have v : exchange y z y = z := by simp [exchange]
  have d : side x ≠ side z := by grind
  have w := s _ _ hz
  exact ⟨h.exchangeAt w w (inverse y z) u v (s _ _ d),
    h.collapseAt w w (inverse y z) u v (c _ _ d)⟩

/-- Every unassigned point retains a unique image. If a new target
is already occupied by an assigned point, merge. Otherwise exchange
the two images. Both operations preserve the previous assignments. -/
theorem Closed.assign (h : Closed P) (s : ∀ i j, P k (exchange i j))
    (c : ∀ i j, P k (collapse i j)) (f : α → α) (xs : List α) :
    ∃ g, P (k*xs.length) g ∧ (∀ x ∈ xs, g x = f x) ∧ ∀ x ∉ xs, ∀ y, g x = g y → x = y := by
  induction xs
  · exact ⟨id, h.pad h.nil (Nat.zero_le _), by simp, by simp⟩
  rename_i x xs ih
  rw [List.length_cons, Nat.mul_succ]
  obtain ⟨g, pg, prev, free⟩ := ih
  by_cases inside : x ∈ xs
  · exact ⟨g, h.pad pg (Nat.le_add_right _ _), by grind, by grind⟩
  by_cases hit : ∃ y ∈ xs, g y = f x
  · refine ⟨collapse (g x) (f x) ∘ g, h.join pg (c _ _), ?_, ?_⟩
    all_goals grind [collapse]
  refine ⟨exchange (g x) (f x) ∘ g, h.join pg (s _ _), ?_, ?_⟩
  · grind [exchange]
  intro i hi y eq
  apply free i (by grind) y
  exact (inverse _ _).injective eq

theorem Closed.full (h : Closed P) (domain : List α) (all : ∀ x, x ∈ domain)
    (side : α → Bool) (opposite : ∀ x, ∃ z, side x ≠ side z)
    (s : ∀ x y, side x ≠ side y → P i (exchange x y))
    (c : ∀ x y, side x ≠ side y → P j (collapse x y)) (le : i ≤ j)
    (f : α → α) : P ((i+j+i)*domain.length) f := by
  have both := h.cross side opposite s c
  obtain ⟨g, pg, eq, _⟩ := h.assign (fun x y => h.pad (both x y).1 (by omega : i+i+i ≤ i+j+i))
    (fun x y => (both x y).2) f domain
  exact (funext (fun x => eq x (all x))) ▸ pg

end Pinwheel.Collective.Transform
