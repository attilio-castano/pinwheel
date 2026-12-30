import Std

/-! A low inhibits a state. A high state and a shared grant pull down
a group. A high group and that same grant inhibit the state in return. -/
namespace Pinwheel.Collective.Concept

open Classical

abbrev Subset (X : Type) := X → Prop
abbrev Context (X G : Type) := X → G → Prop

variable {X G : Type}

def below (s t : Subset X) := ∀ x, s x → t x

def hit (r : Context X G) (s : Subset X) (b : G) := ∃ x, s x ∧ r x b

def miss (r : Context X G) (t : Subset G) (x : X) := ∃ b, t b ∧ r x b

def outside (s : Subset X) : Subset X := fun x => ¬s x

def residual (r : Context X G) (t : Subset G) (x : X) := ∀ b, r x b → t b

def close (r : Context X G) (s : Subset X) := residual r (hit r s)

structure Closure (f : Subset X → Subset X) : Prop where
  grows : ∀ s, below s (f s)
  mono : ∀ {s t}, below s t → below (f s) (f t)
  stable : ∀ s, f (f s) = f s

variable {r : Context X G} {s t : Subset X} {u : Subset G}
    {f : Subset X → Subset X}

theorem below.rfl (s : Subset X) : below s s := by
  exact fun _ h => h

theorem below.trans {v : Subset X} (a : below s t) (b : below t v) : below s v := by
  exact fun x h => b x (a x h)

theorem below.symmEq (a : below s t) (b : below t s) : s = t := by
  funext x; exact propext ⟨a x,b x⟩

theorem adjoint : below (hit r s) u ↔ below s (residual r u) := by
  constructor
  · exact fun p x on b touch => p b ⟨x,on,touch⟩
  rintro p b ⟨x,on,touch⟩; exact p x on b touch

theorem pins (r : Context X G) (s : Subset X) :
    outside (miss r (outside (hit r s))) = close r s := by
  funext x; simp [outside,miss,close,residual]
  exact forall_congr' fun b => by grind

theorem hit.mono (r : Context X G) (st : below s t) : below (hit r s) (hit r t) := by
  rintro b ⟨x,on,touch⟩; exact ⟨x,st x on,touch⟩

theorem close.grows (r : Context X G) (s : Subset X) : below s (close r s) := by
  exact adjoint.mp (below.rfl _)

theorem hit.close (r : Context X G) (s : Subset X) : hit r (close r s) = hit r s := by
  apply below.symmEq (adjoint.mpr (below.rfl _))
  exact hit.mono _ (close.grows _ _)

theorem law (r : Context X G) : Closure (close r) := by
  refine ⟨close.grows r,?_,?_⟩
  · exact fun {_ _} st x done b mem => hit.mono r st _ (done b mem)
  intro s; unfold close at *; rw [show hit r (residual r (hit r s)) = hit r s from hit.close r s]

def column (r : Context X G) (b : G) : Subset X := fun x => ¬r x b

def Fixed (f : Subset X → Subset X) := {c : Subset X // f c = c}

def represent (f : Subset X → Subset X) : Context X (Fixed f) :=
  fun x c => ¬c.val x

theorem closed (r : Context X G) (b : G) : close r (column r b) = column r b := by
  refine below.symmEq ?_ (close.grows _ _)
  intro x inSet touches; obtain ⟨_,off,on⟩ := inSet b touches; exact off on

theorem represent.eq (op : Closure f) : close (represent f) = f := by
  funext s; apply below.symmEq
  · intro x live; apply byContradiction; intro no
    obtain ⟨y,present,absent⟩ := live ⟨f s,op.stable s⟩ no
    exact absent (op.grows s y present)
  intro x yes b edge; apply byContradiction; intro missing
  have sub : below s b.val := fun y on => byContradiction fun out => missing ⟨y,on,out⟩
  have stay := op.mono sub x yes; rw [b.property] at stay; exact edge stay

theorem expressive : Closure f ↔ ∃ (G : Type) (r : Context X G), close r = f := by
  constructor
  · exact fun op => ⟨Fixed f,represent f,represent.eq op⟩
  rintro ⟨G,r,rfl⟩; exact law r

end Pinwheel.Collective.Concept
