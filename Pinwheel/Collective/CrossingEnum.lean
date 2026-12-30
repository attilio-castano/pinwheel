import Pinwheel.Collective.CrossingSend

/-! Cardinalities in Std via repetition-free lists. This is a symbolic
counting argument. There is no enumeration of the large instance. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}

variable {A B : Type} {u : List A} {v : List B}

def grid (u : List A) (v : List B) := u.flatMap fun a => v.map (Prod.mk a)

def Whole (A : Type) (n : Nat) :=
  ∃ u : List A, u.Nodup ∧ u.length = n ∧ ∀ x, x ∈ u

theorem grid.length (u : List A) (v : List B) : (grid u v).length = u.length*v.length := by
  induction u
  · simp [grid]
  rename_i a u ih; rw [grid,List.flatMap_cons,List.length_append,List.length_map,
    List.length_cons,Nat.succ_mul, Nat.add_comm, ← ih]; rfl

theorem grid.mem {a : A} {b : B} : (a,b) ∈ grid u v ↔ a ∈ u ∧ b ∈ v := by
  simp [grid]

theorem grid.unique (a : u.Nodup) (b : v.Nodup) : (grid u v).Nodup := by
  induction u
  · exact List.nodup_nil
  rename_i x u ih; obtain ⟨out,nodup⟩ := List.nodup_cons.mp a
  rw [grid,List.flatMap_cons,List.nodup_append]
  refine ⟨List.Pairwise.map _ ?_ b, ih nodup, ?_⟩
  · intro i j ne eq; exact ne (congrArg Prod.snd eq)
  intro p member q inside eq; obtain ⟨y,_,rfl⟩ := List.mem_map.mp member; subst q
  exact out (grid.mem.mp inside).1

theorem image {f : A → B} (nodup : u.Nodup)
    (inj : ∀ a ∈ u, ∀ b ∈ u, f a = f b → a = b) : (u.map f).Nodup := by
  apply List.pairwise_map.mpr; exact List.Pairwise.imp_of_mem
    (fun ha hb ne eq => ne (inj _ ha _ hb eq)) nodup

theorem Whole.prod (a : Whole A m) (b : Whole B n) : Whole (A × B) (m*n) := by
  obtain ⟨x,nx,rfl,all⟩ := a; obtain ⟨y,ny,rfl,full⟩ := b
  exact ⟨grid x y,grid.unique nx ny,grid.length _ _,fun ⟨_,_⟩ => grid.mem.mpr ⟨all _,full _⟩⟩

def stitch (z : A × (Fin n → A)) : Fin (n+1) → A :=
  Fin.cases z.1 z.2

theorem Whole.arrows (base : Whole A m) (n : Nat) : Whole (Fin n → A) (m^n) := by
  induction n
  · refine ⟨[Fin.elim0],by simp,by simp,?_⟩; intro x; rw [List.mem_singleton]; funext i; exact Fin.elim0 i
  rename_i n ih
  obtain ⟨u,ok,len,all⟩ := base.prod ih
  refine ⟨u.map stitch,image ok ?_,by rw [List.length_map,len,Nat.pow_succ,Nat.mul_comm],?_⟩
  · intro a _ b _ eq; exact Prod.ext (congrFun eq 0) (funext fun i => congrFun eq i.succ)
  intro f; apply List.mem_map.mpr
  refine ⟨(f 0,fun i => f i.succ),all _,?_⟩; funext i; cases i using Fin.cases <;> rfl

theorem Whole.props : Whole Prop 2 := by
  refine ⟨[True,False],by simp,rfl,?_⟩
  intro p; by_cases h : p <;> simp [h]

theorem Whole.masks (n : Nat) : Whole (Set n) (2^n) := by
  exact Whole.props.arrows n

theorem Whole.tables (m n : Nat) : Whole (Table m n) (2^(m*n)) := by
  rw [Nat.pow_mul]; exact (Whole.masks m).arrows n

namespace Layers

def edges : {n : Nat} → Layers n → Nat
  | _, .init _ => 0
  | _, @via m g n => edges g + m*n

theorem tables (g : Layers n) : Whole g.Offer (2^g.edges) := by
  induction g
  · change Whole Unit 1; exact ⟨[()],by simp,rfl,by simp⟩
  rename_i m g n ih; rw [edges, Nat.pow_add]; exact ih.prod (Whole.tables m n)

theorem catalogue (g : Layers n) : ∃ u, g.Book u ∧ u.length ≤ 2^g.edges := by
  obtain ⟨u,uniq,len,full⟩ := g.tables
  let f := fun x => decide (g.Core x)
  exact ⟨u.filter f,⟨uniq.sublist List.filter_sublist,by simp [f,full]⟩,
    len ▸ List.length_filter_le f u⟩

end Layers

end Pinwheel.Collective.Crossing
