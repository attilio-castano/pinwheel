import Pinwheel.Collective.FlowRoleCheck

/-! Each of two nonempty roles has either one or both bits present.
Test all nine cases. In the actual tape only the role is visible. -/
namespace Pinwheel.Collective.Flow.Role

open Duplex Screen

variable {ι : Type} {q : List ι} {f x : Mask ι} {w : List (Action Bool)}
  {a b : Mask Bool} {m : Bool}

def casesOf : List (Bool → Bool) := [id,not,everybody]

def board (a b : Bool → Bool) :=
  (([false,true].filter a).map (Prod.mk false)) ++
  (([false,true].filter b).map (Prod.mk true))

def filled (f : Mask ι) := f ≠ nobody ∧ f ≠ everybody

def appears (q : List ι) (f x : Mask ι) (r b : Bool) :=
  q.any (fun i => (f i == r) && (x i == b))

def checks (w : List (Action Bool)) (a b : Mask Bool) (m : Bool) :=
  casesOf.all fun u => casesOf.all fun v =>
    let g := board u v
    predicts g w (enroll (result g a b m))

theorem observed {r : Mask Bool} (h : ∃ b, r b = true) : r ∈ casesOf := by
  simp only [casesOf,List.mem_cons,List.not_mem_nil,funext_iff]
  obtain ⟨b,v⟩ := h
  cases b <;> cases h₀ : r false <;> cases h₁ : r true <;> simp_all [everybody] <;> grind

theorem available (h : filled f) (r : Bool) : ∃ j, f j = r := by
  unfold filled at h
  cases r <;> simp [nobody,everybody,funext_iff] at h <;> grind

theorem actual (c : Covers q) (h : filled f) (r : Bool) : appears q f x r ∈ casesOf := by
  apply observed
  obtain ⟨j,h⟩ := available h r
  exact ⟨x j,List.any_eq_true.mpr ⟨j,c j,by simp [h]⟩⟩

theorem picture : Copy.image q (tag f x) (board (appears q f x false) (appears q f x true)) := by
  rintro ⟨s,t⟩
  cases s <;> cases t <;> simp [board,appears,tag]

theorem complete [DecidableEq (Mask ι)] (c : Covers q) (h : filled f) (v : Valid w)
    (p : checks w a b m = true) :
    Moves q (enroll x) (w.map (Copy.action f)) (enroll (InPlace.edit x ⟨a ∘ f,b ∘ f,m⟩)) := by
  have u := List.all_eq_true.mp p _ (actual (x:=x) c h false)
  exact certifies c picture v (List.all_eq_true.mp u _ (actual c h true))

end Pinwheel.Collective.Flow.Role
