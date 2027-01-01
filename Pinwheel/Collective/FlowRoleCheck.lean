import Pinwheel.Collective.FlowFallback

/-! For each role carry one representative for each bit that is actually
present. A certificate sees at most two participants per role. -/
namespace Pinwheel.Collective.Flow.Role

open Duplex Screen

variable {ρ ι : Type} {q : List ι} {g : List (ρ × Bool)}
  {x : Mask ι} {f : ι → ρ} {w : List (Action ρ)} {a b : Mask ρ} {m : Bool}

def tag (f : ι → ρ) (x : Mask ι) (i : ι) := (f i,x i)

def matchesAll (g : List (ρ × Bool)) (a : Mask ρ) := g.all (fun t => t.2 == a t.1)

def predicts (g : List (ρ × Bool)) (w : List (Action ρ)) (y : Pool (ρ × Bool)) :=
  let z := finish g (enroll Prod.snd) (w.map (Copy.action Prod.fst))
  g.all fun i => z i == y i

def result (g : List (ρ × Bool)) (a b : Mask ρ) (m : Bool) : Mask (ρ × Bool) :=
  if matchesAll g a then b ∘ Prod.fst else
  if !m && matchesAll g b then a ∘ Prod.fst else Prod.snd

theorem matches_iff (c : Covers q) (u : Copy.image q (tag f x) g) :
    matchesAll g a = true ↔ x = a ∘ f := by
  rw [matchesAll,List.all_eq_true]
  constructor
  · intro h
    exact funext fun j => beq_iff_eq.mp (h (tag f x j) ((u _).mpr ⟨j,c j,rfl⟩))
  rintro rfl i m
  obtain ⟨j,_,rfl⟩ := (u _).mp m
  simp [tag]

theorem actions : (w.map (Copy.action Prod.fst)).map (Copy.action (tag f x)) =
    w.map (Copy.action f) := by
  rw [List.map_map]
  rfl

theorem valid (v : Valid w) : Valid (w.map (Copy.action f)) := by
  intro r h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  rcases v _ m with h|h
  · exact .inl h
  exact .inr fun i => h (f i)

theorem carries {y : Pool (ρ × Bool)} (c : Covers q) (u : Copy.image q (tag f x) g)
    (v : Valid w) (p : predicts g w y = true) :
    Moves q (enroll x) (w.map (Copy.action f)) (y ∘ tag f x) := by
  have r := Copy.copy u (ordered_macro (s:=enroll Prod.snd) (valid (f:=Prod.fst) v))
  rw [actions] at r
  refine ⟨_,r,?_⟩
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp p _ ((u _).mpr ⟨i,c i,rfl⟩))

variable [DecidableEq (Mask ι)]

theorem identified (c : Covers q) (u : Copy.image q (tag f x) g) :
    enroll (result g a b m) ∘ tag f x = enroll (InPlace.edit x ⟨a ∘ f,b ∘ f,m⟩) := by
  have p := matches_iff (a:=a) c u
  have r := matches_iff (a:=b) c u
  cases m <;> simp only [result,InPlace.edit,InPlace.swap,p,r,Bool.false_eq_true,
    Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,if_true,if_false]
  all_goals repeat' first | rfl | split

theorem certifies (c : Covers q) (u : Copy.image q (tag f x) g) (v : Valid w)
    (p : predicts g w (enroll (result g a b m)) = true) :
    Moves q (enroll x) (w.map (Copy.action f)) (enroll (InPlace.edit x ⟨a ∘ f,b ∘ f,m⟩)) := by
  rw [←identified c u]
  exact carries c u v p

end Pinwheel.Collective.Flow.Role
