import Pinwheel.Collective.FlowNamed
import Pinwheel.Collective.FlowReadPhase

/-! A complete criterion for fixed continuations with fresh sites and
arbitrary phase inputs. No word length can separate 6 from 7. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex Screen

variable {ι α : Type} {g : List ι} {s : α → States ι}
  {f : α → Mask (Site ι)} {w : List (Action (Site ι))}

def Possible (g : List ι) (s : α → States ι) (f : α → Mask (Site ι))
    (w : List (Action (Site ι))) :=
  ∀ x, forget (arrive (group g) (start (s x)) w) = enroll (f x)

def slots (n : Nat) := 2*n+3 + 5*Periodic.limit (3*n+1)

theorem unique (u : g.Nodup) : (group g).Nodup := by
  have rule {r : ι → Site ι} (e : Function.Injective r) : (g.map r).Nodup :=
    List.pairwise_map.mpr (u.imp fun t k => t (e k))
  have a := rule (r:=Site.source) (by intro _ _ e; cases e; rfl)
  have b := rule (r:=Site.old) (by intro _ _ e; cases e; rfl)
  have c := rule (r:=Site.now) (by intro _ _ e; cases e; rfl)
  simp [group,List.nodup_append,a,b,c]
  grind

theorem Possible.enough (h : Possible g s f w) : Adapter.Enough (read ∘ s) f := by
  intro x y k
  have e : synced (start (s x)) (start (s y)) := by
    intro i; cases i <;> first | rfl | exact code.mp k _
  apply Adapter.direct_inj
  rw [←h x,←h y]
  exact (stable e).drop

variable [DecidableEq ι]

theorem complete (c : Covers g) (u : g.Nodup) :
    (∃ w, w.length = slots g.length ∧ Possible g s f w) ↔
      ∀ x y, synced (s x) (s y) → f x = f y := by
  constructor
  · rintro ⟨w,_,p⟩ x y k
    exact p.enough _ _ (code.mpr k)
  intro e
  have h : Adapter.Enough (read ∘ s) f := fun x y k => e x y (code.mp k)
  obtain ⟨a⟩ := Adapter.exists_named (cover c) (unique u) h
  refine ⟨word g ++ a.code,?_,?_⟩
  · rw [List.length_append,length,a.time,size,slots]
  intro x
  exact finish (capture c (cover c)) (a.moves x)

theorem iff_any (c : Covers g) (u : g.Nodup) :
    (∃ w, Possible g s f w) ↔ ∀ x y, synced (s x) (s y) → f x = f y := by
  constructor
  · rintro ⟨w,h⟩ x y e
    exact h.enough _ _ (code.mpr e)
  intro e
  obtain ⟨a,_,k⟩ := (complete c u).mpr e
  exact ⟨a,k⟩

end Pinwheel.Collective.Flow.Capture
