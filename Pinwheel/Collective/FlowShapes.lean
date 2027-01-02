import Pinwheel.Collective.FlowTwoValues

/-! The eight exceptional local programs on the four continuation classes.
Anything else factors through an interval test followed by a two-way choice. -/
namespace Pinwheel.Collective.Flow.Circle

open Duplex

variable {f : Phase → Bool} {a b s t : Phase} {w v : List Contact}

def wide : List (List Contact) :=
  let l : Pair := ⟨true,false⟩
  let r : Pair := ⟨false,true⟩
  let mark : Contact := ⟨empty,full,empty⟩
  [[],[mark],[⟨l,empty,empty⟩],[⟨l,empty,l⟩],[⟨l,r,l⟩],[⟨full,empty,r⟩],
    [mark,⟨l,empty,l⟩],[mark,⟨l,r,l⟩]]

def effect (w : List Contact) (s : Phase) := reduce (follow s w)

private def states := [Phase.live,.a4,.a5,.b6,.b7]

def shape (w : List Contact) := states.map (effect w)

def small (w : List Contact) := ∃ a b, ∀ s, effect w s = a ∨ effect w s = b

def exceptional (w : List Contact) := ∃ v ∈ wide, effect w = effect v

private def test (w : List Contact) :=
  let ys := shape w
  let a := effect w .live
  let b := (ys.find? (· != a)).getD a
  ys.all (fun q => q == a || q == b) || (wide.map shape).contains ys

private def pairs : List Pair := [empty,⟨true,false⟩,⟨false,true⟩,full]

set_option maxHeartbeats 1800000 in
private theorem last_table :
    (wide.all fun v => pairs.all fun z => pairs.all fun k => pairs.all fun d =>
      test (⟨z,k,d⟩::v)) = true := by
  decide +kernel

private theorem pair_mem (p : Pair) : p ∈ pairs := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> decide +kernel

private theorem shape_inj (e : shape w = shape v) : effect w = effect v := by
  simp [shape,states] at e
  funext s
  cases s <;> grind

private theorem one_more (h : v ∈ wide) (x : Contact) :
    small (x::v) ∨ exceptional (x::v) := by
  have k := last_table
  simp only [List.all_eq_true] at k
  have m := k v h _ (pair_mem x.answer) _ (pair_mem x.keep) _ (pair_mem x.listen)
  change test (x::v) = true at m
  simp [test,List.all_eq_true] at m
  rcases m with m|⟨a,ha,e⟩
  · let u := effect (x::v) .live
    refine Or.inl ⟨u,((shape (x::v)).find? (· != u)).getD u,fun s => m _ ?_⟩
    exact List.mem_map.mpr ⟨s,by cases s <;> simp [states],rfl⟩
  exact Or.inr ⟨a,ha,shape_inj e.symm⟩

theorem classify (w : List Contact) : small w ∨ exceptional w := by
  induction w
  · exact .inr ⟨[],by simp [wide],rfl⟩
  rename_i x w ih
  rcases ih with ⟨a,b,k⟩|⟨v,h,e⟩
  · exact .inl ⟨a,b,fun s => k (update s x.answer x.keep x.listen)⟩
  have eq : effect (x::w) = effect (x::v) := by
    funext s; exact congrFun e (update s x.answer x.keep x.listen)
  unfold small exceptional
  rw [eq]
  exact one_more h x

theorem wide_ranks :
    (wide.map shape).Nodup ∧
    (wide.map fun w => (shape w).eraseDups.length) = [4,3,3,3,3,3,3,3] ∧
    (wide.all (·.length ≤ 2)) = true := by
  decide +kernel

end Pinwheel.Collective.Flow.Circle
