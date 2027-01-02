import Pinwheel.Collective.FlowTransform

/-! One permanent hold and one reusable. Exact expressiveness on direct
registers with clean workspace. No restriction on duration. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {is : List I} {bits : List (I ⊕ J)} {rs : List (I → Bool)}
  {g : List (Site I J)} {x : Bits I J} {f : Bits I J → Bits I J}
  {fs : List (Bits I J → Bits I J)}

def sealedA {ι : Type} (w : List (Action ι)) := ∀ u ∈ w, u.keep.left = true

def decreasing (f : Bits I J → Bits I J) := ∀ x i, x i = false → f x i = false

theorem permanent {ι : Type} {w : List (Action ι)} {s : Pool ι} {j : ι}
    (h : sealedA w) (g : List ι) (e : s j = .early) : finish g s w j = .early := by
  induction w generalizing s
  · exact e
  rename_i u w ih
  rw [finish_cons]
  apply ih (fun a m => h _ (List.mem_cons_of_mem _ m))
  simp [step,e,advance,h u List.mem_cons_self]

theorem kept {ι : Type} {v w : List (Action ι)} : sealedA (w ++ v) ↔ sealedA w ∧ sealedA v := by
  simp [sealedA]
  grind

theorem kept_batch {ι : Type} {v : List (Vote ι)} {b y : Bool} : sealedA (batch b y v) := by
  simp [sealedA,batch,issue,full]

theorem kept_commit {ι : Type} {v : List (Vote ι)} : sealedA (commit v) := by
  induction v
  · simp [sealedA,commit,rest,flush]
  rename_i a v ih
  cases v
  · simp [sealedA,commit,fuse,issue,flush,full]
  rw [commit]
  simp_all [sealedA,issue,full]

theorem sharp (h : Covers g) (k : Covers bits) (a : Covers is) (b : Covers rs) :
    (∃ w, sealedA w ∧ ∀ x, finish g (stored x) w = stored (f x)) ↔ decreasing f := by
  constructor
  · rintro ⟨w,p,e⟩ x i u
    have y := permanent (s:=stored x) (j:=.bit i) p g (by simp [stored,u])
    rw [e] at y
    simpa [stored] using y
  intro q
  refine ⟨prune is bits rs f,?_,?_⟩
  · simp [prune,decode,lookup,kept,kept_batch,kept_commit]
  intro x
  rw [select h k a b]
  congr 1
  funext i
  unfold decreasing at q
  unfold meet
  cases e : x i
  · exact (q x i e).symm
  simp

end Pinwheel.Collective.Flow
