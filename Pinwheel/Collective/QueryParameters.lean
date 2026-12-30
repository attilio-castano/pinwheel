import Pinwheel.Collective.QueryCount

/-! A support, path and optional mark are unique and sufficient. Use the
same argument for marked tests and the full binary family. -/
namespace Pinwheel.Collective.Query

open Classical Pooling Crossing

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Term f k m}
variable {h : Support f p} {q t : Path p k} {w z₁ : Option (Label f p m)}

def region (u : Term f k m) := live u.form.ask

def hit (v : Label f p m) (u : Term f k m) :=
  ∃ b, u.form.grant v.1.val b v.2

theorem make.region (h : Support f p) (q : Path p k) (w : Option (Label f p m)) :
    Query.region (make h q w) = p := by
  exact requests.live q

theorem make.hit (v : Label f p m) : Query.hit v (make h q w) ↔ w = some v := by
  rcases v with ⟨⟨i,on⟩,a⟩
  constructor
  · rintro ⟨b,_,_,eq⟩; exact eq
  rintro rfl
  exact ⟨_,⟨on.1.on,rfl⟩,on,rfl⟩

theorem make.unique (eq : make h q w = make h t z₁) : q = t ∧ w = z₁ := by
  constructor
  · funext j
    have on : (make h q w).form.ask j.val (q j) := ⟨j.property,rfl⟩
    rw [eq] at on
    exact requests.unique (q := t) on ⟨j.property,rfl⟩
  have labels (v : Label f p m) : w = some v ↔ z₁ = some v :=
    (make.hit (h := h) (q := q) v).symm.trans
      ((iff_of_eq (congrArg (Query.hit v) eq)).trans (make.hit v))
  cases w with
  | some v => exact ((labels v).mp rfl).symm
  | none =>
    cases z₁ with
    | none => rfl
    | some v => exact (labels v).mpr rfl

theorem tracePath (u : Term f k m) (eq : region u = p) :
    ∃ q : Path p k, requests q = u.form.ask := by
  have each : ∀ j : {j // p j}, ∃ c, u.form.ask j.val c := fun j =>
    (show live u.form.ask j.val from eq.symm ▸ j.property)
  obtain ⟨q,all⟩ := axiomOfChoice each
  refine ⟨q,?_⟩
  funext j c
  apply propext
  constructor
  · rintro ⟨x,rfl⟩; exact all ⟨j,x⟩
  intro yes
  have on : p j := eq ▸ (show region u j from ⟨c,yes⟩)
  exact ⟨on,u.path (all ⟨j,on⟩) yes⟩

theorem stamp.present (h : Support f p) (v : Query.Spike f k m) :
    region v.val = p ↔ ∃ d : Path p k × Label f p m, stamp h d.1 d.2 = v := by
  constructor
  · intro eq
    obtain ⟨q,path⟩ := tracePath v.val eq
    obtain ⟨i,b,a,g⟩ := v.property
    have priv : Private f p i := eq ▸ (show Private f (region v.val) i from v.val.label g)
    let lab : Label f p m := (⟨i,priv⟩,a)
    let u := stamp h q lab
    have req : requests q i b := path.symm ▸ v.val.form.includes g
    have yes : u.val.form.grant i b a := ⟨req,priv,rfl⟩
    have low : below (bare u.val) v.val.form :=
      ⟨fun j c z => congrFun (congrFun path j) c ▸ (show requests q j c from z),
        fun _ _ _ z => False.elim z⟩
    exact ⟨(q,lab),Subtype.ext (u.property.full (stamp.fits low yes g))⟩
  rintro ⟨d,rfl⟩
  exact make.region h d.1 (some d.2)

theorem make.present (h : Support f p) (v : Term f k m) :
    Query.region v = p ↔ ∃ d : Path p k × Option (Label f p m), make h d.1 d.2 = v := by
  constructor
  · intro eq
    by_cases has : Marked v
    · obtain ⟨d,same⟩ := (stamp.present h ⟨v,has⟩).mp eq
      exact ⟨(d.1,some d.2),congrArg Subtype.val same⟩
    obtain ⟨q,path⟩ := tracePath v eq
    refine ⟨(q,none),Term.eq (below.anti ⟨?_,?_⟩ ⟨?_,?_⟩)⟩
    · exact fun i b z => congrFun (congrFun path i) b ▸ (show requests q i b from z)
    · rintro _ _ _ ⟨_,_,e⟩; cases e
    · exact fun i b z => (congrFun (congrFun path i) b).mpr z
    exact fun i b a g => False.elim (has ⟨i,b,a,g⟩)
  rintro ⟨d,rfl⟩
  exact make.region h d.1 d.2

end Pinwheel.Collective.Query
