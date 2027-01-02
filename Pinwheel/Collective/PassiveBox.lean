import Pinwheel.Collective.PassiveExtra

/-! Every conjunction can pay for at most 2^(pq) augmented
restrictions. The added positions have no live switches.
Reducing to the original face recovers sensitivity at the others. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
open Options (hits)
open Pooling (bit)
variable {z : Panel p q} {u : Trial p q} {f : Panel p q → A}
variable {w : Switches p} {c : Pattern p q} {s r : Nat → Prop}
variable {e : Box p q} {x y : Extra q} {g : Cube q} {v : Prop}

def restore (a : Fin q) (e : Box p q) : Face p q :=
  fun i => ((e i).1,Fin.cases a id (e i).2)

def force (e : Box p q) (w : Switches p) : Switches p :=
  fun i => (e i).2 = 0 ∨ w i

theorem restore.fill (a : Fin q) (e : Box p q) (w : Switches p) :
    sample e w = fill (restore a e) (force e w) := by
  funext i j b
  simp only [Passive.fill,restore,force,sample,select,lift,widen,Fin.cases_succ]
  cases (e i).2 using Fin.cases <;> simp [Fin.succ_ne_zero]

theorem force.flip (ne : (e i).2 ≠ 0) :
    force e (flip w i) = flip (force e w) i := by
  funext j
  by_cases eq : j = i
  · subst j; simp [force,Passive.flip,ne]
  simp [force,Passive.flip,eq]

theorem Changes.atLive (sensitive : Changes f) (ne : (e i).2 ≠ 0) (w : Switches p) :
    f (sample e w) ≠ f (sample e (flip w i)) := by
  have pos : 0 < q := by omega
  rw [restore.fill ⟨0,pos⟩,restore.fill ⟨0,pos⟩,force.flip ne]
  exact sensitive _ _ _

theorem boxes (p q : Nat) : Whole (Box p q) ((2^q*(q+1))^p) := by
  exact ((Pairs.flags.arrows q).prod (Pairs.fins (q+1))).arrows p

theorem few (c : Pattern p q) : Few (Needs (land c)) ((2^q)^p) := by
  obtain ⟨l,nd,_,full⟩ := boxes p q
  let good (e) := decide (Needs (land c) e)
  refine ⟨l.filter good,?_,fun e hit => List.mem_filter.mpr ⟨full _,decide_eq_true hit⟩⟩
  apply Whole.bound ((Pairs.flags.arrows q).arrows p) (f := fun e i => index (c i) (e i))
    (nd.sublist List.filter_sublist)
  intro x hx y hy eq
  have inList (e) (ok : e ∈ l.filter good) := of_decide_eq_true (List.mem_filter.mp ok).2
  funext i
  exact index.exact (fit (inList x hx) i) (fit (inList y hy) i) (congrFun eq i)

end Pinwheel.Collective.Passive
