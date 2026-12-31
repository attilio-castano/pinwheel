import Pinwheel.Collective.PassivePack

/-! A passive listener can test two signed conjunctions in either
polarity. Checking high on both still gives one conjunction. On each
restriction look for a match destroyed by every single flip. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}

abbrev Panel (p q : Nat) := Fin p → Row q
abbrev Trial (p q : Nat) := Panel p q → Prop
abbrev Face (p q : Nat) := Fin p → Edge q
abbrev Pattern (p q : Nat) := Fin p → Cube q
abbrev Switches (p : Nat) := Fin p → Prop

def land (c : Pattern p q) (z : Panel p q) := ∀ i, (c i).read (z i)

def fill (e : Face p q) (w : Switches p) : Panel p q :=
  fun i => lift (e i) (w i)

def flip (w : Switches p) (i : Fin p) : Switches p :=
  fun j => if j = i then ¬w j else w j

def Changes (f : Panel p q → A) :=
  ∀ e w i, f (fill e w) ≠ f (fill e (flip w i))

def Critical (t : Trial p q) (e : Face p q) :=
  ∃ w, t (fill e w) ∧ ∀ i, ¬t (fill e (flip w i))

inductive Allowed : Trial p q → Prop
  | all (c : Pattern p q) : Allowed (land c)
  | mixed (c d : Pattern p q) : Allowed (fun z => land c z ∧ ¬land d z)
  | two (c d : Pattern p q) : Allowed (fun z => ¬land c z ∧ ¬land d z)

variable {c d : Pattern p q} {e : Face p q} {w : Switches p}

theorem land.cut (ok : land c (fill e w)) (no : ¬land c (fill e (flip w i))) : Cut (c i) (e i) := by
  obtain ⟨j,miss⟩ := not_forall.mp no
  by_cases same : j = i
  · subst j
    exact ⟨w i,flip w i i,ok i,miss⟩
  exact False.elim (miss (by simpa [fill,flip,same] using ok j))

theorem constrained (yes : Critical (land c) e) (i : Fin p) : Relevant (c i) (c i) (e i) := by
  obtain ⟨_,ok,no⟩ := yes
  exact Or.inl (land.cut ok (no i))

theorem mixed (yes : Critical (fun z => land c z ∧ ¬land d z) e) (i : Fin p) :
    Relevant (c i) (d i) (e i) := by
  obtain ⟨w,⟨ok,off⟩,no⟩ := yes
  by_cases all : ∀ v, (c i).read (lift (e i) v)
  · have on : land c (fill e (flip w i)) := by
      intro j
      by_cases same : j = i
      · subst j; exact all _
      simpa [fill,flip,same] using ok j
    have changed := Classical.byContradiction (fun h => no i ⟨on,h⟩)
    refine Or.inr ⟨all,flip w i i,w i,changed i,?_⟩
    intro here
    apply off
    intro j
    by_cases same : j = i
    · subst j; exact here
    simpa [fill,flip,same] using changed j
  obtain ⟨v,bad⟩ := not_forall.mp all
  exact Or.inl ⟨w i,v,ok i,bad⟩

theorem spare (three : 3 ≤ p) (i j : Fin p) : ∃ k, k ≠ i ∧ k ≠ j := by
  apply Classical.byContradiction
  intro h
  have forced (k : Fin p) : k = i ∨ k = j := by
    by_cases yes : k = i
    · exact Or.inl yes
    exact Or.inr (Classical.byContradiction fun no => h ⟨k,yes,no⟩)
  have e₀ := forced ⟨0,by omega⟩
  have e₁ := forced ⟨1,by omega⟩
  have e₂ := forced ⟨2,by omega⟩
  simp only [Fin.ext_iff] at e₀ e₁ e₂
  omega

theorem two (three : 3 ≤ p) (yes : Critical (fun z => ¬land c z ∧ ¬land d z) e) : False := by
  obtain ⟨w,⟨u,r⟩,no⟩ := yes
  obtain ⟨i,left⟩ := not_forall.mp u
  obtain ⟨j,right⟩ := not_forall.mp r
  obtain ⟨k,a,b⟩ := spare three i j
  apply no k
  refine ⟨fun h => left ?_,fun h => right ?_⟩
  · simpa [fill,flip,Ne.symm a] using h i
  simpa [fill,flip,Ne.symm b] using h j

def Cube.both (c d : Cube q) : Cube q :=
  ⟨fun i b => c.pos i b ∨ d.pos i b,fun i b => c.neg i b ∨ d.neg i b⟩

theorem both (c d : Pattern p q) :
    (fun z => land c z ∧ land d z) = land (fun i => (c i).both (d i)) := by
  funext z
  apply propext
  constructor
  · rintro ⟨u,r⟩ i j b
    exact ⟨fun h => h.elim (u i j b).1 (r i j b).1,fun h => h.elim (u i j b).2 (r i j b).2⟩
  intro ok
  exact ⟨fun i j b => ⟨fun h => (ok i j b).1 (Or.inl h),fun h => (ok i j b).2 (Or.inl h)⟩,
    fun i j b => ⟨fun h => (ok i j b).1 (Or.inr h),fun h => (ok i j b).2 (Or.inr h)⟩⟩

end Pinwheel.Collective.Passive
