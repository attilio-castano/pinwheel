import Pinwheel.Collective.PassiveCount

/-! Reserve position zero for the all-on choice. It has no literal
and a known coin so it costs nothing in the packed code. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
open Options (hits)
open Pooling (bit)
variable {z : Panel p q} {u : Trial p q} {f : Panel p q → A}
variable {w : Switches p} {c : Pattern p q} {s r : Nat → Prop}

abbrev Extra (q : Nat) := Coins q × Fin (q+1)
abbrev Box (p q : Nat) := Fin p → Extra q

def widen (x : Extra q) : Edge (q+1) := (Fin.cases false x.1,x.2)

def pad (c : Cube q) : Cube (q+1) :=
  ⟨Fin.cases (fun _ => False) c.pos, Fin.cases (fun _ => False) c.neg⟩

def select (x : Extra q) (v : Prop) : Row q :=
  fun j => lift (widen x) v j.succ

def sample (e : Box p q) (w : Switches p) : Panel p q :=
  fun i => select (e i) (w i)

def Needs (u : Trial p q) (e : Box p q) :=
  ∃ w, u (sample e w) ∧ ∀ i, (e i).2 ≠ 0 → ¬u (sample e (flip w i))

noncomputable def index (c : Cube q) (x : Extra q) : Coins q :=
  fun j => mark (pad c) 0 (widen x) j.succ

variable {e : Box p q} {x y : Extra q} {g : Cube q} {v : Prop}

theorem pad.read : (pad g).read (lift (widen x) v) ↔ g.read (select x v) := by
  constructor
  · exact fun h i b => h i.succ b
  intro h i b
  cases i using Fin.cases
  · simp [pad]
  rename_i j
  exact h j b

theorem index.exact (a : Fits (pad g) 0 (widen x)) (b : Fits (pad g) 0 (widen y))
    (eq : index g x = index g y) : x = y := by
  have id : widen x = widen y := by
    apply mark.exact a b
    funext i
    cases i using Fin.cases
    · rw [mark.anchor,mark.anchor]; rfl
    rename_i j
    exact congrFun eq j
  have snd := congrArg Prod.snd id
  refine Prod.ext ?_ snd
  funext j
  have same := congrFun (congrArg Prod.fst id) j.succ
  exact same

theorem fit (go : Needs (land c) e) (i : Fin p) : Fits (pad (c i)) 0 (widen (e i)) := by
  obtain ⟨w,yes,no⟩ := go
  have start : (pad (c i)).read (lift (widen (e i)) (w i)) := pad.read.mpr (yes i)
  refine ⟨ready start,?_⟩
  by_cases z : (e i).2 = 0
  · exact Or.inr z
  apply Or.inl
  suffices h : Cut (pad (c i)) (widen (e i)) from h.spot
  refine ⟨w i,flip w i i,start,?_⟩
  intro after
  apply no i z
  intro j
  by_cases h : j = i
  · subst j; exact pad.read.mp after
  simpa [sample,flip,h] using yes j

end Pinwheel.Collective.Passive
