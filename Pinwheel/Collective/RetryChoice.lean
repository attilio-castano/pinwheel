import Pinwheel.Collective.RetrySweep
import Pinwheel.Collective.Adjacent
import Pinwheel.Collective.OrderPrice

/-! Place an arbitrary map on either side of a binary choice,
leaving the other side alone. All wires in this file denote
passing samples, with true for a pass. -/
namespace Pinwheel.Collective.Retry

open Transform
open Feedback (Below)

abbrev Map (k : Nat) := Fin k → Fin k

def Acts (n : Nat) (f : Map k) (u : List Bool) :=
  u.length = 2*k*n ∧
    ∀ q : Fin k, run k q.val u = (f q).val ∧ cost k q.val u = (2*k-2)*n

def Choose (n : Nat) (f g : Map k) :=
  ∃ u v, Below u v ∧ Acts n f u ∧ Acts n g v

def Either (k n : Nat) (f : Map k) :=
  Choose n id f ∧ Choose (2*n) f id

variable {k n r : Nat} {f g a b : Map k} {u v : List Bool}
variable (hk : 3 ≤ k)

theorem Acts.seq (one : Acts n f u) (two : Acts r g v) :
    Acts (n+r) (g ∘ f) (u++v) := by
  refine ⟨by simp only [List.length_append,one.1,two.1,Nat.mul_add],?_⟩
  intro q
  rw [sum,join,(one.2 q).1,(one.2 q).2,(two.2 (f q)).2,Nat.mul_add]
  exact ⟨(two.2 _).1,rfl⟩

theorem Choose.seq (one : Choose n f g) (two : Choose r a b) :
    Choose (n+r) (a ∘ f) (b ∘ g) := by
  obtain ⟨u,v,o,x,y⟩ := one
  obtain ⟨l,h,t,i,j⟩ := two
  exact ⟨_,_,o.seq t,x.seq i,y.seq j⟩

theorem Either.seq (one : Either k n f) (two : Either k r g) :
    Either k (n+r) (g ∘ f) := by
  refine ⟨one.1.seq two.1,?_⟩
  rw [Nat.mul_add]
  exact one.2.seq two.2

theorem blank : Choose 0 (id : Map k) id := by
  exact ⟨[],[],Below.same _,by simp [Acts,run,cost],by simp [Acts,run,cost]⟩

theorem cells {x y : Fin k} (m : Mode) (place : x.val+1 = y.val) :
    (block k x.val m).length = 2*k*1 := by
  cases m <;> simp [block,Cycle.off,cell] <;> omega

theorem ordered (k i : Nat) {a b : Mode} (pair : Below (cell a) (cell b)) :
    Below (block k i a) (block k i b) := by
  exact ((Below.same _).seq pair).seq (Below.same _)

include hk in
theorem elementary {x y : Fin k} (place : x.val+1 = y.val) :
    Acts 1 (id : Map k) (block k x.val .keep) ∧
    Acts 1 (collapse x y) (block k x.val .merge) ∧
    Acts 1 (exchange x y) (block k x.val .swap) := by
  have site : x.val+1 < k := by omega
  refine ⟨⟨cells _ place,?_⟩,⟨cells _ place,?_⟩,⟨cells _ place,?_⟩⟩
  · intro q
    simpa [effect] using placed hk q.isLt site .keep
  · intro q
    obtain ⟨op,c⟩ := placed hk q.isLt site .merge
    rw [op,c,Nat.mul_one]
    simp [collapse,effect,place,Fin.ext_iff,apply_ite Fin.val]
  intro q
  obtain ⟨op,c⟩ := placed hk q.isLt site .swap
  rw [op,c,Nat.mul_one]
  simp [exchange,effect,place,Fin.ext_iff,apply_ite Fin.val]

include hk in
theorem idle (n : Nat) : Choose n (id : Map k) id := by
  induction n
  · exact blank
  rename_i n ih
  have base := (elementary hk (x := ⟨0,by omega⟩) (y := ⟨1,by omega⟩) rfl).1
  exact ih.seq ⟨_,_,Below.same _,base,base⟩

include hk in
theorem closed : Closed (Either k) := by
  refine ⟨⟨blank,blank⟩,fun a b => a.seq b,?_⟩
  intro m n f ok le
  rw [show n = m+(n-m) by omega]
  exact ok.seq (g := id) ⟨idle hk _,idle hk _⟩

include hk in
theorem neighbors : Neighbors (Either k) := by
  intro x y near
  obtain ⟨stay,merge,swap⟩ := elementary hk near
  have all : Choose 1 (exchange x y) (exchange x y) :=
    ⟨_,_,Below.same _,swap,swap⟩
  have opt : Choose 1 id (exchange x y) :=
    ⟨_,_,ordered _ _ (a := .keep) (b := .swap) ⟨rfl,rfl⟩,stay,swap⟩
  have single : Choose 1 (collapse x y) (exchange x y) :=
    ⟨_,_,ordered _ _ (a := .merge) (b := .swap) ⟨rfl,rfl⟩,merge,swap⟩
  have back : exchange x y ∘ exchange x y = id := funext (inverse x y)
  have preserve : collapse x y ∘ exchange x y = collapse x y := by
    funext i
    simp [exchange,collapse]
    grind
  have first := all.seq opt
  have second := all.seq single
  rw [back] at first
  rw [preserve,back] at second
  exact ⟨⟨opt,first⟩,⟨⟨_,_,ordered _ _ (a := .keep) (b := .merge) ⟨rfl,rfl⟩,stay,merge⟩,
    second⟩⟩

include hk in
theorem universal (f g : Map k) :
    Choose (2*(2*(k-1)*k) + 2*(k-1)*k) f g := by
  have l := (closed hk).route (neighbors hk) f
  have r := (closed hk).route (neighbors hk) g
  exact l.2.seq r.1

end Pinwheel.Collective.Retry
