import Pinwheel.Collective.FlowTransform

/-! Concrete enumeration. The first bit is the least significant. Rows
vary faster than columns in a table index. Cells are grouped by output. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J] {is : List I} {js : List J}

def put (x : I → Bool) (i : I) (b : Bool) : I → Bool := fun j => if i = j then b else x j

def labels : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: is => (labels is).flatMap fun x => [put x i false, put x i true]

def indices (is : List I) (js : List J) : List (I ⊕ J) :=
  is.map Sum.inl ++ js.map Sum.inr

def layout (is : List I) (js : List J) : List (Site I J) :=
  let ps := indices is js
  ps.map Site.bit ++ ps.map Site.inv ++ (labels is).map Site.row ++
    ps.flatMap (fun i => (labels js).map (Site.cell i))

theorem label_count : (labels is).length = 2^is.length := by
  induction is
  · rfl
  rename_i i is ih
  simp [labels,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,Nat.pow_succ]

theorem found (x : I → Bool) (is : List I) : ∃ y ∈ labels is, ∀ i ∈ is, x i = y i := by
  induction is
  · simp [labels]
  rename_i i is ih
  obtain ⟨y,m,w⟩ := ih
  refine ⟨put y i (x i),?_,?_⟩
  · rw [labels,List.mem_flatMap]
    refine ⟨y,m,?_⟩
    cases x i <;> simp
  simp [put]
  grind

theorem label_cover (a : Covers is) : Covers (labels is) := by
  intro x
  obtain ⟨y,m,w⟩ := found x is
  rwa [show x = y by exact funext fun i => w i (a i)]

omit [DecidableEq I] [DecidableEq J] in
theorem indices_cover (a : Covers is) (b : Covers js) : Covers (indices is js) := by
  rintro (i|j)
  · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (a i)))
  exact List.mem_append.mpr (.inr (List.mem_map_of_mem (b j)))

theorem layout_cover (a : Covers is) (b : Covers js) : Covers (layout is js) := by
  have d := indices_cover a b
  have l := label_cover a
  have r := label_cover b
  intro j
  unfold Covers at d l r
  cases j <;> simp [layout,d,l,r]

theorem layout_count : (layout is js).length =
    2*(is.length + js.length) + 2^is.length + (is.length + js.length)*2^js.length := by
  simp [layout,label_count,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  simp [indices]
  omega

end Pinwheel.Collective.Flow
