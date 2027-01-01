import Pinwheel.Collective.RectanglePrefix
import Pinwheel.Collective.CheckpointSurvivors

/-! The precise list of rectangles tested by a physical panel of ports. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
open Checkpoint (Test Entry blocks slots tape passes status readMask yeses count)
variable {ι : Type} {g : List ι} {i : ι} {c a o v p : Field ι} {flags : List (Field ι)}
  {τ : ι → Box} {d n : Nat} {f : ι → Nat} {x y : Label} {ls : List (List Box)}
  {us : List (Column ι)} {u w : ι → List Test} {zs : List Nat}

def panel (g : List ι) (τ : ι → Box) (flags : List (Field ι)) :=
  flags.map fun p => (g.filter p).map τ

def votesOf (ls : List (List Box)) (x y : Label) := ls.map fun l => active l x y

def oddAt (offset : Nat) : Skew.Line := fun j => (j-offset)%2 == 1

theorem oddRead : oddAt n (n+count (votesOf ls x y)) = read ls x y := by
  induction ls
  · simp [oddAt,votesOf,count,read]
  rename_i l ls ih
  change oddAt n (n+count (active l x y::votesOf ls x y)) = _
  rw [read]
  cases a : active l x y <;> cases b : read ls x y <;>
    simp [oddAt,count,b] at ih ⊢ <;> omega

theorem decode (e : Checkpoint.Dedicated g o flags)
    (h : ∀ i, Member g o i → v i = (τ i).holds x y) :
    yeses g v flags = votesOf (panel g τ flags) x y := by
  simp only [votesOf,panel,yeses,List.map_map]
  apply List.map_eq_map_iff.mpr
  intro p m
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Checkpoint.speak,List.any_eq_true,Bool.and_eq_true,active,
    List.any_map,List.any_filter]
  constructor
  · rintro ⟨i,j,t,u⟩
    exact ⟨i,j,u,(h i ⟨j,e _ m _ j u⟩).symm.trans t⟩
  rintro ⟨i,j,u,t⟩
  exact ⟨i,j,(h i ⟨j,e _ m _ j u⟩).trans t,u⟩

end Pinwheel.Collective.Rectangle
