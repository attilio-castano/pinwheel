import Pinwheel.Collective.RectanglePanel

/-! Two physically independent choices per listener. Any pair of words at the head of the roster. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
open Checkpoint (Test Entry blocks slots tape passes status readMask yeses count)
variable {ι : Type} {g : List ι} {i : ι} {c a o v p : Field ι} {flags : List (Field ι)}
  {τ : ι → Box} {d n : Nat} {f : ι → Nat} {x y : Label} {ls : List (List Box)}
  {us : List (Column ι)} {u w : ι → List Test} {zs : List Nat}
variable {lhs rhs : List (Label → Bool)} {filt : ι → Label → Bool}

structure Side (n d : Nat) (fs : List (Label → Bool)) (filt : ι → Label → Bool)
    (u : ι → List Test) : Prop where
  size : fs.length = d
  len : ∀ i, (u i).length = d
  asks : ∀ i, ∀ x : Label, x.length = n → accepted (u i) fs x = filt i x

def Shown (d : Nat) (lhs rhs : List (Label → Bool)) (zs : List Nat) (x y : Label) :=
  Listen.encode d (zs.headD 0) = Listen.bits lhs x ∧
  Listen.encode d (zs.tail.headD 0) = Listen.bits rhs y

def leftTest (τ : ι → Box) (i : ι) := (τ i).a

def rightTest (τ : ι → Box) (i : ι) := (τ i).b

theorem side (e : lhs.length = d) (b : ∀ i, Eligible n lhs (filt i)) :
    ∃ u, Side n d lhs filt u := by
  let u := fun i => Classical.choose (b i)
  refine ⟨u,e,fun i => ?_,fun i => ?_⟩
  · exact (Classical.choose_spec (b i)).1.trans e
  exact (Classical.choose_spec (b i)).2

theorem testPair (l : Side n us.length lhs (leftTest τ) u)
    (r : Side n us.length rhs (rightTest τ) w) (a : x.length = n) (b : y.length = n)
    (showing : Shown us.length lhs rhs zs x y) :
    (Checkpoint.book i (Checkpoint.blocks us [u,w]) zs).pass = (τ i).holds x y := by
  have h : ∀ v ∈ [u,w], (v i).length = us.length := by
    intro v t
    simp at t
    rcases t with rfl|rfl
    · exact l.len i
    · exact r.len i
  rw [Checkpoint.localBook h]
  simp only [List.map_cons,List.map_nil,Checkpoint.evaluate,Checkpoint.carry,showing.1,showing.2,
    Checkpoint.unit,Bool.and_true]
  exact congr (congrArg Bool.and (l.asks i x a)) (r.asks i y b)

theorem same (e : Standings.Same us.length f us) :
    Standings.Aligned us.length f (slots (Checkpoint.blocks us [u,w])) := by
  rw [Checkpoint.layout]
  intro p m
  simp at m
  exact m ▸ e

end Pinwheel.Collective.Rectangle
