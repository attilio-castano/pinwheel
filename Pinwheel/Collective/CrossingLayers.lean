import Pinwheel.Collective.CrossingSpan

/-! Layered graphs with arbitrary finite widths. Each owner chooses one bit
per possible edge. Indices of incoming rows are destination first. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}

abbrev Set (n : Nat) := Fin n → Prop
abbrev Table (m n : Nat) := Fin n → Set m

def source (r : Table m n) : Set m := fun j => ∃ i, r i j

def target (r : Table m n) : Set n := fun i => ∃ j, r i j

inductive Layers : Nat → Type where
  | init (n : Nat) : Layers n
  | via {m : Nat} (g : Layers m) (n : Nat) : Layers n

namespace Layers

def Offer : {n : Nat} → Layers n → Type
  | _, .init _ => Unit
  | _, @via m g n => Offer g × Table m n

def Le : {n : Nat} → (g : Layers n) → g.Offer → g.Offer → Prop
  | _, .init _, _, _ => True
  | _, .via g _, x, y => Le g x.1 y.1 ∧ ∀ i j, x.2 i j → y.2 i j

/-- All start positions are possible. Each crossing requires the same
edge, at the same time, from each participant. -/
def visit : {n : Nat} → (g : Layers n) → g.Offer → g.Offer → Set n
  | _, .init _, _, _, _ => True
  | _, .via g _, x, y, i => ∃ j, y.2 i j ∧ x.2 i j ∧ visit g x.1 y.1 j

def succeeds (g : Layers n) (x y : g.Offer) := ∃ i, g.visit x y i

/-- Exactly the positions requested by the next layer have inputs. -/
def Tight : {n : Nat} → (g : Layers n) → g.Offer → Set n → Prop
  | _, .init _, _, _ => True
  | _, .via g _, x, t => t = target x.2 ∧ Tight g x.1 (source x.2)

def Core (g : Layers n) (x : g.Offer) := ∃ t, g.Tight x t

variable {g : Layers n} {a b c : g.Offer}

theorem Le.refl (a : g.Offer) : g.Le a a := by
  induction g
  · trivial
  rename_i m g n ih; exact ⟨ih _, fun _ _ h => h⟩

theorem Le.trans (x : g.Le a b) (y : g.Le b c) : g.Le a c := by
  induction g
  · trivial
  rename_i m g n ih; rw [Le] at x y ⊢
  exact ⟨ih x.1 y.1, fun i j h => y.2 i j (x.2 i j h)⟩

theorem Le.anti (x : g.Le a b) (y : g.Le b a) : a = b := by
  induction g
  · exact Subsingleton.elim (α := Unit) a b
  rename_i m g n ih; rw [Le] at x y
  exact Prod.ext (ih x.1 y.1) (funext fun i => funext fun j => propext ⟨x.2 i j, y.2 i j⟩)

theorem Tight.empty {t : Set n} (tidy : g.Tight a t) (none : ∀ i, ¬t i) (b : g.Offer) :
    g.Le a b := by
  induction g
  · trivial
  rename_i m g n ih; rw [Tight] at tidy; rw [Le]
  have bad (i j) : ¬a.2 i j := fun yes => none i (by rw [tidy.1]; exact ⟨j,yes⟩)
  exact ⟨ih tidy.2 (by simp [source,bad]) _, fun i j h => False.elim (bad i j h)⟩

theorem combine {r z : Table m n} {p : Set m} :
    (∀ i j, r i j → z i j ∧ p j) ↔
    (∀ i j, r i j → z i j) ∧ ∀ j, source r j → p j := by
  constructor
  · exact fun h => ⟨fun i j e => (h i j e).1, fun j ⟨i,e⟩ => (h i j e).2⟩
  exact fun ⟨f,h⟩ i j e => ⟨f i j e,h j ⟨i,e⟩⟩

theorem Tight.extract {t : Set n} (tidy : g.Tight a t) (x : X → g.Offer)
    (k : X → Prop)
    (vary : ∀ y : g.Offer, In fs fun b => k b ∧ ∀ i, t i → g.visit (x b) y i) :
    In fs fun b => k b ∧ g.Le a (x b) := by
  induction g generalizing k
  · exact (vary ()).iff (by simp [Le,visit])
  rename_i m g n ih; rw [Tight] at tidy; rw [tidy.1] at vary
  let cond := fun b => k b ∧ ∀ i j, a.2 i j → (x b).2 i j
  apply In.iff (ih tidy.2 (fun b => (x b).1) cond ?_) (by simp [Le,cond,and_left_comm,and_comm])
  intro y
  let p := fun i j b => (x b).2 i j ∧ g.visit (x b).1 y j
  have kept := In.gather (fs := fs) (k := k) p a.2 (fun s => vary (y,s))
  exact kept.iff fun b => by unfold p cond; rw [combine, ← and_assoc]

theorem Tight.visits {t : Set n} (tidy : g.Tight a t) (i : Fin n) (hit : t i) :
    g.visit a a i := by
  induction g
  · trivial
  rename_i m g n ih; rw [Tight] at tidy; rw [tidy.1] at hit
  obtain ⟨j, edge⟩ := hit; rw [visit]; exact ⟨j,edge,edge,ih tidy.2 j ⟨i,edge⟩⟩

theorem Core.dead (tidy : g.Core a) (empty : ¬ g.succeeds a a) (b : g.Offer) :
    g.Le a b := by
  obtain ⟨t,ok⟩ := tidy; exact ok.empty (fun i hit => empty ⟨i,ok.visits i hit⟩) _

theorem Core.column (tidy : g.Core a) (live : g.succeeds a a)
    (x : X → g.Offer)
    (vary : ∀ y : g.Offer, In fs fun b => g.succeeds (x b) y) :
    In fs fun b => g.Le a (x b) := by
  cases g
  · exact (vary ()).iff (fun b => by simpa [succeeds,visit,Le] using live)
  rename_i m g; obtain ⟨_,t⟩ := tidy; rw [Tight] at t
  obtain ⟨i,j,edge,_⟩ := live
  let cond := fun b => ∀ i j, a.2 i j → (x b).2 i j
  apply In.iff (t.2.extract (fun b => (x b).1) cond ?_) (by simp [Le,cond,and_comm])
  intro y
  let p := fun i j b => (x b).2 i j ∧ g.visit (x b).1 y j
  have kept := In.collect (fs := fs) p a.2 ⟨i,j,edge⟩ (fun s => vary (y,s))
  exact kept.iff fun _ => combine

def zero : {n : Nat} → (g : Layers n) → g.Offer
  | _, .init _ => ()
  | _, .via g _ => (zero g,fun _ _ => False)

theorem zero_none (g : Layers m) (x : (g.via n).Offer) :
    ¬ (g.via n).succeeds x (g.via n).zero := by
  simp [succeeds,visit,zero]

theorem Core.negative {u : (g.via p).Offer} (tidy : (g.via p).Core u)
    (x : X → (g.via p).Offer)
    (vary : ∀ y : (g.via p).Offer, In fs fun b => ¬ (g.via p).succeeds (x b) y) :
    In fs fun b => (g.via p).Le u (x b) := by
  have one : In fs (fun _ => True) := (vary (g.via p).zero).iff (fun z => iff_true_intro (zero_none _ _))
  by_cases live : (g.via p).succeeds u u
  · exact tidy.column live x (fun y => (In.toggle one (vary y)).iff (by simp))
  exact one.iff fun _ => (iff_true_intro (tidy.dead live _)).symm

end Layers

end Pinwheel.Collective.Crossing
