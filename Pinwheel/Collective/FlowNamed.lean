import Pinwheel.Collective.FlowAdapter

/-! A direct register with named sites. Route the finite adapter to
these addresses without installing a separate array of indexed bits. -/
namespace Pinwheel.Collective.Flow.Adapter

open Screen Duplex Colors

variable {ι α : Type} {g : List ι} {k f : α → Mask ι} {x : Mask ι}
  [DecidableEq ι]

def place (c : Covers g) (i : ι) : Fin g.length :=
  ⟨g.idxOf i,List.idxOf_lt_length_iff.mpr (c i)⟩

def row (g : List ι) (x : Mask ι) : SetOf g.length := x ∘ g.get

theorem address (c : Covers g) (i : ι) : g.get (place c i) = i := by
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (c i))

theorem layout (c : Covers g) (u : g.Nodup) :
    Route.covers g (some ∘ place c) (List.finRange g.length) := by
  intro j
  refine ⟨fun _ => ⟨g.get j,c _,?_⟩,fun _ => List.mem_finRange _⟩
  apply congrArg some
  exact Fin.ext (u.idxOf_getElem _ j.isLt)

theorem region (c : Covers g) : Route.region (some ∘ place c) (enroll (row g x)) = enroll x := by
  funext i
  change enroll (row g x) (place c i) = _
  simp only [enroll,showAt,row,Function.comp_apply,address,nobody]
  rfl

theorem row_enough (c : Covers g) (e : Enough k f) :
    Enough (row g ∘ k) (row g ∘ f) := by
  intro i j t
  apply congrArg (row g)
  apply e
  funext a
  simpa only [row,Function.comp_apply,address] using congrFun t (place c a)

def named (c : Covers g) (u : g.Nodup)
    (t : Does (row g ∘ k) (row g ∘ f) (5*Periodic.limit g.length)) :
    Stage g (enroll ∘ k) enroll f (5*Periodic.limit g.length) :=
  ⟨(t.route (layout c u)).code,(t.route (layout c u)).time,fun x => by
    have a := (layout c u).moves (t.moves x)
    simpa only [Function.comp_apply,Stage.route,region] using a⟩

theorem exists_named (c : Covers g) (u : g.Nodup) (e : Enough k f) :
    Nonempty (Stage g (enroll ∘ k) enroll f (5*Periodic.limit g.length)) := by
  obtain ⟨a⟩ := fixed.mpr (row_enough c e)
  exact ⟨named c u a⟩

end Pinwheel.Collective.Flow.Adapter
