import Pinwheel.Collective.QueryRises

/-! Construct a test from a support, one demand per row and an optional
private approval. These parameters also enumerate the exact costs. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Term f k m}

abbrev Path (s : Rows n) (k : Nat) := {i // s i} → Fin k

abbrev Label (f : Rows n → A) (s : Rows n) (m : Nat) := {i // Private f s i} × Fin m

def requests (q : Path p k) : Demand n k := fun i b => ∃ h : p i, q ⟨i,h⟩ = b

def marks (w : Option (Label f p m)) (i : Fin n) (a : Fin m) :=
  ∃ h : Private f p i, w = some (⟨i,h⟩,a)

variable {q : Path p k} {w : Option (Label f p m)}

theorem requests.live (q : Path p k) : Query.live (requests q) = p := by
  funext j
  apply propext
  constructor
  · rintro ⟨_,h,_⟩; exact h
  exact fun h => ⟨_,h,rfl⟩

theorem requests.unique (x : requests q i b) (y : requests q i c) : b = c := by
  obtain ⟨_,rfl⟩ := x
  obtain ⟨_,rfl⟩ := y
  rfl

theorem marks.single {v : Fin m} (x : marks w i a) (y : marks w j v) : i = j ∧ a = v := by
  obtain ⟨_,rfl⟩ := x
  obtain ⟨_,eq⟩ := y
  have e := Option.some.inj eq
  exact ⟨congrArg (fun z => z.1.val) e,congrArg Prod.snd e⟩

def make (h : Support f p) (q : Path p k) (w : Option (Label f p m)) : Term f k m :=
  ⟨⟨requests q, fun i b a => requests q i b ∧ marks w i a,fun _ _ _ x => x.1,
    fun _ _ x => by rw [requests.live,h.full]; exact x.choose⟩,
    by rw [requests.live]; exact h,fun _ _ _ x y => requests.unique x y,
    fun _ _ _ x => by rw [requests.live]; exact x.2.choose,
    fun _ _ _ _ _ _ x y => marks.single x.2 y.2⟩

def stamp (h : Support f p) (q : Path p k) (w : Label f p m) : Spike f k m :=
  ⟨make h q (some w),w.1.val, q ⟨w.1.val,w.1.property.1.on⟩, w.2,
    ⟨w.1.property.1.on,rfl⟩,w.1.property,rfl⟩

theorem extend (yes : x.ask i b) (a : Fin m) : ∃ v : Spike f k m,
    v.val.form.grant i b a ∧ below (bare v.val) x := by
  obtain ⟨s,sub,priv⟩ := (x.relevant yes).origin
  have each : ∀ j : {j // s j}, ∃ c, x.ask j.val c ∧ (j.val = i → c = b) := by
    intro j
    by_cases eq : j.val = i
    · exact ⟨b,eq.symm ▸ yes,fun _ => rfl⟩
    obtain ⟨c,u⟩ := sub _ j.property
    exact ⟨c,u,fun e => False.elim (eq e)⟩
  obtain ⟨q,on⟩ := axiomOfChoice each
  refine ⟨stamp ⟨i,priv⟩ q (⟨i,priv⟩,a),⟨⟨priv.1.on,(on ⟨i,_⟩).2 rfl⟩,priv,rfl⟩,?_,?_⟩
  · rintro j _ ⟨h,rfl⟩; exact (on ⟨j,h⟩).1
  exact fun _ _ _ h => False.elim h

theorem stamp.fits (d : below (bare u) x) (on : u.form.grant i b a) (yes : x.grant i b a) :
    below u.form x := by
  refine ⟨d.1,?_⟩
  intro j c v h
  obtain ⟨rfl,rfl⟩ := u.single on h
  exact u.path (u.form.includes on) (u.form.includes h) ▸ yes

theorem stamp.order (pos : 0 < m)
    (lo : ∀ v : Spike f k m, below (bare v.val) x → below (bare v.val) y)
    (hi : ∀ v : Spike f k m, below v.val.form x → below v.val.form y) : below x y := by
  constructor
  · intro i b h
    obtain ⟨v,on,d⟩ := extend h ⟨0,pos⟩
    exact (lo v d).1 i b (v.val.form.includes on)
  intro i b a h
  obtain ⟨v,on,d⟩ := extend (x.includes h) a
  exact (hi v (fits d on h)).2 i b a on

def strip (u : Term f k m) : Term f k m :=
  ⟨bare u,u.support,fun _ _ _ x y => u.path x y,fun _ _ _ h => False.elim h,
    fun _ _ _ _ _ _ h => False.elim h⟩

end Pinwheel.Collective.Query
