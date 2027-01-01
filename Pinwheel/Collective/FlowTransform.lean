import Pinwheel.Collective.FlowWrite

/-! Compose arbitrary transformations at the same register, including ordered
noncommuting ones. Dropping the wipe implements intersection instead. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}
  {fs : List (Bits I J → Bits I J)}

def prune (is : List I) (bits : List (I ⊕ J)) (rs : List (I → Bool)) (f : Bits I J → Bits I J) :=
  decode bits ++ lookup is rs f ++ commit (bits.map storeBit)

def pipeline (is : List I) (bits : List (I ⊕ J)) (rs : List (I → Bool)) (fs : List (Bits I J → Bits I J)) :=
  fs.flatMap (table is bits rs)

def compute (x : Bits I J) (fs : List (Bits I J → Bits I J)) :=
  fs.foldl (fun z f => f z) x

theorem transform (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    finish g (stored x) (table is bits rs f) = stored (f x) := by
  rw [table,finish_append,finish_append,writeBack,finish_append]
  change finish g (prepared g is bits rs f x) (commit (bits.map storeBit)) = _
  rw [written h k (load_prepared h k a b) cleared (fun _ => ready_data)]
  congr 1

theorem select (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    finish g (stored x) (prune is bits rs f) = stored (meet x (f x)) := by
  rw [prune,finish_append,finish_append]
  exact written h k (load_result h k a b) remembered (fun _ => result_bit)

theorem execute (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    finish g (stored x) (pipeline is bits rs fs) = stored (compute x fs) := by
  induction fs generalizing x
  · rfl
  rename_i f fs ih
  rw [pipeline,List.flatMap_cons,finish_append,transform h k a b]
  exact ih

theorem pipeline_valid : Valid (pipeline is bits rs fs) := by
  induction fs
  · simp [Valid,pipeline]
  rename_i f fs ih
  rw [pipeline,List.flatMap_cons,valid_append]
  exact ⟨register_valid,ih⟩

theorem cost (m : 0 < bits.length) :
    (pipeline is bits rs fs).length = fs.length * (3*bits.length + rs.length + 1) := by
  induction fs
  · simp [pipeline]
  rename_i f fs ih
  rw [pipeline,List.flatMap_cons,List.length_append,register_size m,← pipeline,ih,
    List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end Pinwheel.Collective.Flow
