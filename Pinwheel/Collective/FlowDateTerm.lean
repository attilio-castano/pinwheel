import Pinwheel.Collective.FlowDateBridge

/-! Finite networks of a single operation. Both the supply and the admission rule can vary. -/
namespace Pinwheel.Collective.Flow.Date

variable {X : Type} {m n k j : Nat} {v l r : List (X → Nat)}
  {x y z : X} {u w f g : X → Nat} {a b : X → Prop}
  {ok : List (X → Nat) → Prop}

def answers (l : List (X → Nat)) (x : X) := l.map (fun f => f x)
def gate (l : List (X → Nat)) (x : X) := mex (answers l x)
def width (m : Nat) (l : List (X → Nat)) := l.length ≤ m

inductive Built (ok : List (X → Nat) → Prop) (v : List (X → Nat)) : (X → Nat) → Prop where
  | source {f : X → Nat} (val : f ∈ v) : Built ok v f
  | apply {l : List (X → Nat)} (can : ok l) (inputs : ∀ f ∈ l, Built ok v f) :
      Built ok v (gate l)

abbrev Term (m : Nat) (v : List (X → Nat)) := Built (width m) v

def SameTo (f : X → Nat) (x y : X) (k : Nat) := ∀ j ≤ k, f x = j ↔ f y = j
def Agree (v : List (X → Nat)) (x y : X) (k : Nat) := ∀ f ∈ v, SameTo f x y k
def Causal (v : List (X → Nat)) (f : X → Nat) := ∀ x y, Agree v x y (f x) → f y = f x

theorem answer : j ∈ answers l x ↔ ∃ f ∈ l, f x = j := by
  exact List.mem_map

theorem Agree.symm (e : Agree v x y k) : Agree v y x k := by
  exact fun _ h _ b => (e _ h _ b).symm

theorem Agree.earlier (e : Agree v x y k) (t : j ≤ k) : Agree v x y j := by
  exact fun _ h _ b => e _ h _ (Nat.le_trans b t)

theorem Agree.read (e : Agree l x y k) (t : j ≤ k) :
    j ∈ answers l x ↔ j ∈ answers l y := by
  rw [answer,answer]
  exact exists_congr fun f => and_congr_right fun r => e f r j t

theorem gate_causal : Causal l (gate l) := by
  intro x y h
  apply code.mpr
  refine ⟨fun a => avoids ((h.read (Nat.le_refl _)).mpr a),?_⟩
  intro j t
  exact (h.read (Nat.le_of_lt t)).mp (prior t)

theorem Causal.preserve (e : Causal v f) (a : Agree v x y k) : SameTo f x y k := by
  rintro j m
  constructor
  · rintro rfl; exact e x y (a.earlier m)
  rintro rfl; exact e y x (a.symm.earlier m)

theorem Built.causal (b : Built ok v f) : Causal v f := by
  induction b
  · rename_i a m
    exact fun x y h => (h a m _ (Nat.le_refl _)).mp rfl
  rename_i l _ _ ih
  intro x y h
  exact gate_causal x y (fun g e => (ih g e).preserve h)

def atTime (k : Nat) (_ : X) := k
def fill (l : List Nat) := l.map (atTime (X:=X))

def test (k : Nat) (l : List (X → Nat)) := gate (fill (List.range k) ++ l)

theorem filled {s : List Nat} : answers (fill s) x = s := by
  simp [answers,fill,List.map_map,Function.comp_def,atTime]

theorem constant (e : k ≤ m) : Term m v (atTime k) := by
  induction k using Nat.strongRecOn
  rename_i k ih
  have h : atTime (X:=X) k = gate (fill (List.range k)) := by
    funext x
    rw [gate,filled,numeral]; rfl
  rw [h]
  apply Built.apply (by simpa [width,fill])
  intro g q
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp q
  have y := List.mem_range.mp t
  exact ih i y (by omega)

theorem useTest (b : k+l.length ≤ m) (h : ∀ f ∈ l, Term m v f) :
    Term m v (test k l) := by
  unfold test
  apply Built.apply (by simpa [width,fill])
  intro f m
  rcases List.mem_append.mp m with t|t
  · obtain ⟨j,e,rfl⟩ := List.mem_map.mp t
    have z := List.mem_range.mp e
    exact constant (by omega)
  exact h f t

theorem question : test k l x = k ↔ k ∉ answers l x := by
  unfold test gate
  rw [code,show answers (fill (List.range k) ++ l) x = List.range k ++ answers l x by
    rw [answers,List.map_append]; exact congrArg (· ++ _) filled]
  simp
  exact fun _ _ b => Or.inl b

theorem up : test k [f] x = k+1 ↔ f x = k := by
  by_cases h : f x = k
  · unfold test gate
    rw [show answers (fill (List.range k) ++ [f]) x = List.range (k+1) by
    rw [List.range_succ,answers,List.map_append,List.map_singleton,h]; exact congrArg (· ++ _) filled]
    exact iff_of_true numeral h
  have t : test k [f] x = k := question.mpr (by simp [answers,Ne.symm h])
  rw [t]
  omega

end Pinwheel.Collective.Flow.Date
