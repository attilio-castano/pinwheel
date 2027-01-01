import Pinwheel.Collective.FlowHubCompile

/-! The elimination and hub algorithms are independent of how labels
are stored. Compile with concrete vectors, use functional masks in proofs. -/
namespace Pinwheel.Collective.Flow.Relabel

open InPlace
variable {α β : Type} {e : α → β} {f : α → α} {h : β → β}
  {x y z : α} {l : List α} {b : Bool} {k : Nat}
  [DecidableEq α] [DecidableEq β]

def Link (e : α → β) (f : α → α) (h : β → β) := ∀ x, h (e x) = e (f x)

def edit (e : α → β) (s : InPlace.Edit α) : InPlace.Edit β := ⟨e s.a,e s.b,s.merge⟩

def step (e : α → β) (s : Hub.Step α) : Hub.Step β := ⟨e s.to,s.merge⟩

omit [DecidableEq α] [DecidableEq β] in
theorem mem (u : Function.Injective e) : e x ∈ l.map e ↔ x ∈ l := by
  rw [List.mem_map]
  simp [u.eq_iff]

theorem erase (u : Function.Injective e) : (l.map e).erase (e x) = (l.erase x).map e := by
  induction l
  · rfl
  rename_i y l ih
  by_cases h : y = x
  · subst y; simp
  have d : e y ≠ e x := fun j => h (u j)
  simp [h,d,ih]

theorem exchange (u : Function.Injective e) :
    swap (e x) (e y) (e z) = e (swap x y z) := by
  simp [swap,u.eq_iff,apply_ite e]

theorem Link.after (p : Link e f h) (u : Function.Injective e) (x y : α) :
    Link e (swap x y ∘ f) (swap (e x) (e y) ∘ h) := by
  intro i
  simp [p i,exchange u]

theorem Link.before (p : Link e f h) (u : Function.Injective e) (x y : α) :
    Link e (f ∘ swap x y) (h ∘ swap (e x) (e y)) := by
  intro i
  simp [exchange u,p _]

theorem Link.place (p : Link e f h) (u : Function.Injective e) (x : α) :
    Link e (put x f) (put (e x) h) := by
  intro i
  simp [put,p i,u.eq_iff,apply_ite e]

theorem Link.both (p : Link e f h) (u : Function.Injective e) (x : α) :
    Link e (Hub.fixBoth x f) (Hub.fixBoth (e x) h) := by
  intro i
  simp [Hub.fixBoth,p x,p i,u.eq_iff,apply_ite e]

theorem Link.eliminate (p : Link e f h) (u : Function.Injective e) (l : List α) :
    InPlace.reduce h (l.map e) = (InPlace.reduce f l).map (edit e) := by
  induction l generalizing f h
  · rfl
  rename_i x l ih
  simp only [List.map_cons,InPlace.reduce,p x,u.eq_iff,mem u]
  split
  · exact ih p
  split
  · rw [ih (p.after u x (f x)),List.map_append]; rfl
  rw [ih (p.place u x)]; rfl

theorem Link.trace (p : Link e f h) (u : Function.Injective e) (z : α) (b : Bool)
    (l : List α) (k : Nat) :
    Hub.trace (e z) b k h (l.map e) = (Hub.trace z b k f l).map (step e) := by
  induction k generalizing f h l
  · rfl
  rename_i k ih
  rw [Hub.trace,Hub.trace]
  simp only [Hub.next,p z,u.eq_iff,mem u]
  by_cases j : f z = z
  · cases l
    · simp [j]
    rename_i a l
    by_cases y : f a = a ∨ b = true ∧ f a = z
    · simp only [if_pos j,List.map_cons,p a,u.eq_iff,if_pos y,List.nil_append]
      exact ih p _
    simp only [if_pos j,List.map_cons,p a,u.eq_iff,if_neg y,List.singleton_append,List.map_cons]
    cases b <;> simp [ih (p.before u z a),step]
    exact ih (p.before u z a) (a::l)
  by_cases a : f z ∈ l
  · simp [j,a,erase u,ih (p.before u z (f z)),step]
  simp [j,a,ih (p.both u z),step]

theorem Link.missing (p : Link e f h) (u : Function.Injective e) (l : List α) :
    Hub.hole (l.map e) h = (Hub.hole l f).map e := by
  rw [Hub.hole,Hub.hole,List.find?_map]
  have r (x y) : (e x == e y) = (x == y) := Bool.eq_iff_iff.mpr (by simp [u.eq_iff])
  simp [Function.comp_def,List.any_map,p _,r]

theorem Link.walk (p : Link e f h) (u : Function.Injective e) (z : α) (l : List α) :
    Hub.plan (e z) (l.map e) h = (Hub.plan z l f).map (step e) := by
  unfold Hub.plan
  rw [erase u,p.missing u]
  cases Hub.hole l f
  · simp [p.trace u]
  rename_i y
  simp [(p.after u z y).trace u,step]

end Pinwheel.Collective.Flow.Relabel
