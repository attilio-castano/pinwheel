import Std

/-! Raw observations of a fixed population with arbitrary size.
Use threshold predicates to avoid any assumption about a decoder. -/
namespace Pinwheel.Collective.Pooling

open Classical

variable {A I : Type}

def Below (le : A → A → Prop) (p : A → Prop) (x : A) :=
  ∀ y, p y → le x y

def Inf (le : A → A → Prop) (p : A → Prop) (x : A) :=
  Below le p x ∧ ∀ a, Below le p a → le a x

def Read (e : A → I → Nat) (p : A → Prop) (i : I) (t : Nat) :=
  ∀ x, p x → t ≤ e x i

def Enough (e : A → I → Nat) (le : A → A → Prop) (yes : A → Prop) :=
  ∀ p q, (∃ x, p x) → (∃ x, q x) → Read e p = Read e q →
    ∀ a b, Inf le p a → Inf le q b → (yes a ↔ yes b)

def Embeds (e : A → I → Nat) (le : A → A → Prop) :=
  ∀ a b, le a b ↔ ∀ i, e a i ≤ e b i

structure Reduced (le : A → A → Prop) (meet : A → A → A) (yes : A → Prop) : Prop where
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  glb : ∀ {t x y}, le t (meet x y) ↔ le t x ∧ le t y
  separate : ∀ x y, (∀ z, yes (meet x z) ↔ yes (meet y z)) → x = y

variable {le : A → A → Prop} {meet : A → A → A} {yes : A → Prop}
variable {a b : A} {p q : A → Prop} {e : A → I → Nat}

def admit (p : A → Prop) (z : A) := fun x => p x ∨ x = z

def above (le : A → A → Prop) (a : A) := fun x => le a x

def pool (p q : A → Prop) := fun x => p x ∨ q x

theorem Reduced.left (r : Reduced le meet yes) (x y : A) : le (meet x y) x := by
  exact (r.glb.mp (r.refl _)).1

theorem Reduced.right (r : Reduced le meet yes) (x y : A) : le (meet x y) y := by
  exact (r.glb.mp (r.refl _)).2

theorem Reduced.admit (r : Reduced le meet yes) (f : Inf le p a) (z : A) :
    Inf le (Pooling.admit p z) (meet a z) := by
  constructor
  · rintro x (mem|rfl)
    · exact r.trans (r.left _ _) (f.1 _ mem)
    exact r.right _ _
  intro x below
  exact r.glb.mpr ⟨f.2 _ (fun y hit => below y (Or.inl hit)),below _ (Or.inr rfl)⟩

theorem Reduced.faithful (r : Reduced le meet yes) (ok : Enough e le yes)
    (eq : Read e p = Read e q) (f : Inf le p a) (g : Inf le q b) : a = b := by
  apply r.separate
  intro z
  apply ok (Pooling.admit p z) (Pooling.admit q z) ⟨z,Or.inr rfl⟩ ⟨z,Or.inr rfl⟩ _ _ _ (r.admit f _) (r.admit g _)
  funext i t
  have on := congrFun (congrFun eq i) t
  simp [Read,Pooling.admit,or_imp,forall_and] at on ⊢
  simp [on]

theorem Reduced.cone (r : Reduced le meet yes) (a : A) : Inf le (above le a) a := by
  exact ⟨fun _ h => h,fun _ bound => bound a (r.refl a)⟩

theorem Reduced.union (r : Reduced le meet yes) (f : Inf le p a) (g : Inf le q b) :
    Inf le (pool p q) (meet a b) := by
  constructor
  · rintro x (l|h)
    · exact r.trans (r.left _ _) (f.1 x l)
    exact r.trans (r.right _ _) (g.1 x h)
  intro t low
  exact r.glb.mpr ⟨f.2 _ (fun x h => low x (Or.inl h)),g.2 _ (fun x h => low x (Or.inr h))⟩

theorem Reduced.sufficient (r : Reduced le meet yes) (emb : Embeds e le) :
    Enough e le yes := by
  intro p q _ _ same a b f g
  have cut (x : A) : Below le p x ↔ Below le q x := by
    have descend (u : A → Prop) : Below le u x ↔ ∀ i, Read e u i (e x i) :=
      ⟨fun lo i y mem => (emb _ _).mp (lo y mem) i,
       fun bits y mem => (emb _ _).mpr fun i => bits i y mem⟩
    rw [descend,descend,same]
  have eq := r.anti (g.2 _ ((cut _).mp f.1)) (f.2 _ ((cut _).mpr g.1))
  rw [eq]

end Pinwheel.Collective.Pooling
