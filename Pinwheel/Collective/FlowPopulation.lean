import Pinwheel.Collective.FlowCopy

/-! A universally timed report survives arbitrary duplication of represented
roles, even if copies start at different phases inside the same hold. -/
namespace Pinwheel.Collective.Flow.Copy

open Duplex

variable {α ι σ : Type} {f : α → ι} {g : List ι} {q : List α} {u : Action ι}
  {a : States α} {p : σ → States ι} {s : Pool ι} {b : Pair} {k : σ} {j : α}
  {w : List (Action ι)}

abbrev Lifts (s : Pool ι) := {t : States ι // forget t = s}

def family (s : Pool ι) (l : Lifts s) := l.val

theorem initial_choices (u : image q f g) (e : forget a = s ∘ f) :
    Related q f g a (family s) := by
  classical
  have atSite (i : ι) : ∃ ph, hold ph = s i ∧
      (i ∈ g → ∃ j ∈ q, f j = i ∧ a j = ph) := by
    by_cases t : i ∈ g
    · obtain ⟨j,m,rfl⟩ := (u i).mp t
      exact ⟨a j,congrFun e j,fun _ => ⟨j,m,rfl,rfl⟩⟩
    exact ⟨encode s i,congrFun decode_encode i,by simp [t]⟩
  refine ⟨fun j m => (u _).mpr ⟨j,m,rfl⟩,?_,?_⟩
  · intro j
    let y := fun i => if i = f j then a j else encode s i
    have h : forget y = s := by
      funext i
      by_cases v : i = f j
      · subst i
        simpa [forget,y] using congrFun e j
      simpa [forget,y,v] using (congrFun (decode_encode (s:=s)) i)
    exact ⟨⟨y,h⟩,by simp [family,y]⟩
  let t := fun i => (atSite i).choose
  have h : forget t = s := funext fun i => (atSite i).choose_spec.1
  exact ⟨⟨t,h⟩,fun i => (atSite i).choose_spec.2⟩

theorem equality {r z : Report α} (v : r.words = z.words)
    (h : ∀ i, r.finish i = z.finish i ∧ r.offers i = z.offers i ∧ r.holds i = z.holds i) : r = z := by
  have a : r.finish = z.finish := funext fun i => (h i).1
  have b : r.offers = z.offers := funext fun i => (h i).2.1
  have c : r.holds = z.holds := funext fun i => (h i).2.2
  cases r; cases z; simp_all

theorem copy {r : Report ι} (u : image q f g) (ok : Realizes g s w r) :
    Realizes q (s ∘ f) (w.map (action f)) (expand f r) := by
  intro t e
  have h := initial_choices u e
  have m (k : Lifts s) : report (play g (family s k) w) = r := ok _ k.property
  obtain ⟨pub,pay⟩ := h.replay (xs:=r.words) (fun k => congrArg Report.words (m k))
  apply equality pub
  intro i
  obtain ⟨k,v⟩ := h.each i
  obtain ⟨a₁,b₁,c₁⟩ := pay k _ v
  rw [←m k]
  simp only [report,expand,Function.comp_apply,forget,a₁,b₁,c₁,and_self]

theorem substitute {y : Pool ι} (u : image q f g) (ok : Moves g s w y) :
    Moves q (s ∘ f) (w.map (action f)) (y ∘ f) := by
  obtain ⟨r,h,rfl⟩ := ok
  exact ⟨_,copy u h,rfl⟩

end Pinwheel.Collective.Flow.Copy
