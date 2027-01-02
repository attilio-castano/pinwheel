import Pinwheel.Collective.FlowDuoBook

/-! Obstructions to using the same renewal bits on every slot. Work
with raw phases so that a late vote during early expiry is allowed. -/
namespace Pinwheel.Collective.Flow.Marker

open Duplex Screen Basis

variable {p q r : States Bool} {a : Action Bool} {i : Bool} {w : List (Action Bool)}
  {f c d : Pair} {s : Phase}

def oppositeSites (h : Hold) (p q : States Bool) :=
  hold (p false) = h ∧ p true = .live ∧ hold (q true) = h ∧ q false = .live

def sharp (p : States Bool) := ∀ i, p i ≠ .a5

def uniform (w : List (Action Bool)) (c : Pair) := ∀ a ∈ w, a.keep = c

theorem stays_sharp (e : a.keep.left = false) (k : sharp p) : sharp (next sites a p) := by
  intro j
  have m := k j
  unfold next
  cases h : p j <;> grind [update]

theorem late_vote (k : c.right = false) (u : hold (update s f c d) = .late) : f.right = true := by
  cases s <;> grind [update,hold]

theorem no_listen (k : c.right = false) (v : f.right = true)
    (u : update s f c d = .live) : d.right = false := by
  cases s <;> grind [update]

theorem inherited (h : s ≠ .a5) (y : d.right = false)
    (u : hold (update s f c d) = .late) : hold s = .late := by
  cases s <;> grind [update,hold]

theorem source {o : Offer} (u : o ≠ .silent) (k : (sites.any fun j => offers a p j == o) = true) :
    ∃ j, p j = .live ∧ a.offer j = o := by
  obtain ⟨j,_,e⟩ := List.any_eq_true.mp k
  refine ⟨j,?_⟩
  cases m : p j <;> simp [offers,state,off,m] at e <;> grind

theorem other (h : hold (p i) = .late) (v : (vote sites a p).right = true) : p (!i) = .live := by
  obtain ⟨j,t,_⟩ := source (a:=a) (p:=p) (o:=.right) (by decide) v
  have k : j ≠ i := fun e => by subst j; simp [t,hold] at h
  cases i <;> cases j <;> grind

theorem prior (e : a.keep.right = false) (h : sharp p) (k : sharp q)
    (pair : oppositeSites .late (next sites a p) (next sites a q)) :
    oppositeSites .late p q := by
  obtain ⟨pf,pt,qt,qf⟩ := pair
  have y := late_vote e pf
  have z := late_vote e qt
  have u := inherited (h false) (no_listen e z qf) pf
  have v := inherited (k true) (no_listen e y pt) qt
  exact ⟨u,other u y,v,other v z⟩

theorem pulls_back (h : sharp p) (k : sharp q) (t : uniform w empty)
    (u : oppositeSites .late (play sites p w).finish (play sites q w).finish) :
    oppositeSites .late p q := by
  induction w generalizing p q
  · exact u
  rename_i a w ih
  have ef : a.keep = empty := t _ List.mem_cons_self
  have e : a.keep.left = false := by rw [ef]; rfl
  exact prior (by rw [ef]; rfl) h k (ih (stays_sharp e h) (stays_sharp e k)
    (fun b m => t b (List.mem_cons_of_mem _ m)) u)

theorem phase_five :
    ∃ (p q : States Bool) (a : Action Bool), a.keep = empty ∧
      oppositeSites .late (next sites a p) (next sites a q) ∧ ¬oppositeSites .late p q := by
  refine ⟨fun i => if i then .live else .a5, fun i => if i then .a5 else .live,
    ⟨fun _ => .right,fun _ => empty,empty⟩,rfl,?_⟩
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,fun e => Hold.noConfusion e.1⟩

end Pinwheel.Collective.Flow.Marker
