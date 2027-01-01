import Pinwheel.Collective.CancelLocal

/-! One effective slot on a tested domain removes exactly two if they are both present, otherwise nothing. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

structure Edge (u : Action ι) (xs : List ι) (x y : ι) : Prop where
  a : x ∈ xs
  b : y ∈ xs
  different : x ≠ y
  speakers : ∀ i ∈ xs, u.offer i ≠ .silent ↔ i = x ∨ i = y
  links : ∀ i ∈ xs, ∀ j ∈ xs, arrow u i j = true ↔ i = x ∧ j = y ∨ i = y ∧ j = x

theorem Small.edge (h : Small (u::w) xs) (a : x ∈ xs) (b : y ∈ xs)
    (xy : arrow u x y = true) : Edge u xs x y := by
  have yx := h.opposite a b xy
  have ne : x ≠ y := by rintro rfl; rw [h.loop a] at xy; contradiction
  refine ⟨a,b,ne,fun _ => h.only a b xy,?_⟩
  intro i ai j aj
  constructor
  · intro e
    have left := (h.only a b xy ai).mp (speaks e)
    have right := (h.only a b xy aj).mp (speaks (h.opposite ai aj e))
    have := h.loop ai
    grind
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> assumption

theorem Small.split (h : Small (u::w) xs) :
    quiet u xs ∨ ∃ i j, Edge u xs i j := by
  by_cases q : quiet u xs
  · exact Or.inl q
  unfold quiet at q
  simp at q
  obtain ⟨i,a,j,b,e⟩ := q
  exact .inr ⟨i,j,h.edge a b e⟩

theorem Edge.omit (e : Edge u xs x y) (sub : ys ⊆ xs) (no : x ∉ ys ∨ y ∉ ys) : quiet u ys := by
  intro i a j b
  rw [←Bool.not_eq_true,e.links i (sub a) j (sub b)]
  grind

theorem Edge.remove [DecidableEq ι] (e : Edge u xs x y) :
    stage u xs = (xs.filter (· != x)).filter (· != y) := by
  rw [stage,List.filter_filter]
  apply List.filter_congr
  intro j b
  apply Bool.eq_iff_iff.mpr
  simp [keep]
  have a := e.a
  have c := e.b
  have attack := e.links
  grind

theorem Edge.cost (e : Edge u xs x y) (nod : xs.Nodup) :
    (stage u xs).length + 2 = xs.length := by
  classical
  rw [e.remove,←nod.erase_eq_filter,←(nod.erase x).erase_eq_filter]
  have b : y ∈ xs.erase x := (List.mem_erase_of_ne e.different.symm).mpr e.b
  have p := List.length_pos_of_mem b
  rw [List.length_erase_of_mem e.a] at p
  rw [List.length_erase_of_mem b,List.length_erase_of_mem e.a]
  omega

theorem Edge.flip (e : Edge u xs x y) : Edge u xs y x := by
  refine ⟨e.b,e.a,e.different.symm,?_,?_⟩
  · exact fun i h => (e.speakers i h).trans or_comm
  exact fun i a j b => (e.links i a j b).trans or_comm

theorem Edge.unique (e : Edge u xs x y) (f : Edge u xs i j) :
    i = x ∧ j = y ∨ i = y ∧ j = x := by
  apply (e.links _ f.a _ f.b).mp
  exact (f.links _ f.a _ f.b).mpr (.inl ⟨rfl,rfl⟩)

end Pinwheel.Collective.Cancel
