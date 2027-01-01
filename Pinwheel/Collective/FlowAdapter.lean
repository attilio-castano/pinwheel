import Pinwheel.Collective.FlowStage
import Pinwheel.Collective.FlowPeriodicTable
import Pinwheel.Collective.FlowLabels

/-! The exact test for a fixed continuation of a direct register.
Compile finite instances by choosing one row for every used address. -/
namespace Pinwheel.Collective.Flow.Adapter

open Duplex Screen Colors

variable {α β γ : Type} {n : Nat}
  {a : α → β} {d : α → γ} {l : List α}
  {k f : α → SetOf n}

def Enough (a : α → β) (d : α → γ) := ∀ x y, a x = a y → d x = d y

def read [DecidableEq β] (l : List α) (a : α → β) (d : α → γ) (other : γ) (i : β) :=
  (l.find? fun x => decide (a x = i)).elim other d

def prepared (h : SetOf n → SetOf n) :=
  Periodic.pad (Periodic.limit n) (Labels.compile Periodic.blockAt h)

theorem same (h : SetOf n → SetOf n) : prepared h = Periodic.fixed h := by
  rw [prepared,Labels.compile_eq]
  rfl

def table (h : SetOf n → SetOf n) :
    Stage (List.finRange n) enroll enroll h (5*Periodic.limit n) :=
  ⟨(prepared h).map Binary.emit,by simp [same,Periodic.fixed_clock.2],fun _ => by
    rw [same]
    exact Periodic.fixed_effect⟩

theorem Enough.read [DecidableEq β] (z : Enough a d) (c : Covers l)
    (other : γ) (x : α) : Adapter.read l a d other (a x) = d x := by
  unfold Adapter.read
  cases h : l.find? (fun y => decide (a y = a x))
  · have u := List.find?_eq_none.mp h x (c x)
    simp at u
  rename_i y
  have t := List.find?_some h
  exact z y x (of_decide_eq_true t)

theorem Enough.extend (z : Enough a d) (other : γ) :
    ∃ h : β → γ, ∀ x, h (a x) = d x := by
  classical
  refine ⟨fun u => if e : ∃ x, a x = u then d e.choose else other,?_⟩
  intro x
  have e : ∃ y, a y = a x := ⟨x,rfl⟩
  dsimp only
  rw [dif_pos e]
  exact z _ _ e.choose_spec

theorem direct_inj {ι : Type} {x y : Mask ι} (h : enroll x = enroll y) : x = y := by
  funext i
  have e := congrFun h i
  simp [enroll,showAt,nobody] at e
  grind

abbrev Does (k f : α → SetOf n) (t : Nat) :=
  Stage (List.finRange n) (enroll ∘ k) enroll f t

def fromTable (k f : α → SetOf n) (h : SetOf n → SetOf n)
    (ok : ∀ x, h (k x) = f x) : Does k f (5*Periodic.limit n) :=
  ⟨(table h).code,(table h).time,fun x => by rw [←ok x]; exact (table h).moves (k x)⟩

local instance tableEq : DecidableEq (SetOf n) := InPlace.equal

def compile (k f : α → SetOf n) (c : Covers l) (z : Enough k f) :
    Does k f (5*Periodic.limit n) :=
  fromTable k f (read l k f nobody) (z.read c nobody)

theorem necessary {t : Nat} (u : Does k f t) : Enough k f := by
  intro x y e
  exact direct_inj (u.forget (x:=x) (y:=y) (by simp [e]))

theorem fixed : Nonempty (Does k f (5*Periodic.limit n)) ↔ Enough k f := by
  constructor
  · exact fun ⟨u⟩ => necessary u
  intro z
  obtain ⟨h,e⟩ := z.extend nobody
  exact ⟨fromTable k f h e⟩

theorem possible : (∃ t, Nonempty (Does k f t)) ↔ Enough k f := by
  exact ⟨fun ⟨_,⟨u⟩⟩ => necessary u,fun z => ⟨_,fixed.mpr z⟩⟩

end Pinwheel.Collective.Flow.Adapter
