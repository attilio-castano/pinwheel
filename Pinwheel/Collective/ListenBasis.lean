import Pinwheel.Collective.ListenLiteral

/-! One position per label followed by a probe attains the exact-charge bound. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered)
open Standings (Field)

variable {ι : Type} {g : List ι} {i j v : ι} {h a : Field ι}
  {xs ys : List (Field ι)} {bs cs ms : List Bool} {d k n m : Nat} {b : Bool}

def spot [DecidableEq ι] (j : ι) : Field ι := fun i => decide (i = j)
def basis [DecidableEq ι] (g : List ι) := g.map spot

def finalProbe (n : Nat) := List.replicate n false ++ [true]

def block (g : List ι) (a : Field ι) := g.map fun j => !a j

def tests (g : List ι) (a : Field ι) := block g a ++ [false]

variable [DecidableEq ι]

theorem probeBit : hits (basis g ++ [h]) (tests g a) (finalProbe g.length) i =
    (if i ∈ g then a i else true).toNat := by
  induction g
  · simp [basis,tests,block,finalProbe,hits,score,first,none]
  rename_i j g ih
  change hits (spot j :: (basis g ++ [h])) ((!a j) :: tests g a)
    (finalProbe (g.length+1)) i = _
  rw [finalProbe,List.replicate_succ,List.cons_append,←finalProbe,hitStep,ih]
  by_cases e : i = j
  · subst i
    cases a j <;> simp [spot]
  · simp [spot,e]

theorem literal : Exact g (basis g ++ [h]) := by
  intro a
  refine ⟨tests g a,finalProbe g.length,?_,?_,?_⟩
  · simp [basis,tests,block]
  · simp [basis,finalProbe]
  · intro i m
    rw [probeBit,if_pos m]

theorem complement (outside : v ∉ g) (a : Field ι) :
    let q := fun i => (a i == a v)
    ∀ i ∈ v::g, hits (basis g ++ [spot v]) (tests g q) (finalProbe g.length) i =
      (a i == a v).toNat := by
  intro q i m
  rw [probeBit]
  rcases List.mem_cons.mp m with e|p
  · simp [e,outside]
  · rw [if_pos p]

theorem oneLess (outside : v ∉ g) : Arbitrary (v::g) (basis g ++ [spot v]) := by
  intro a
  refine ⟨tests g (fun i => a i == a v),finalProbe g.length,?_,?_,
    (fun n => if n=1 then a v else !a v),?_⟩
  · simp [basis,tests,block]
  · simp [basis,finalProbe]
  · intro i m
    rw [complement outside a i m]
    cases a i <;> cases a v <;> rfl

theorem offset :
    whenAt (basis g) (List.replicate g.length true) i = g.idxOf i + 1 := by
  induction g
  · rfl
  rename_i j g ih
  rw [basis,List.map_cons,List.length_cons,List.replicate_succ,first,List.idxOf_cons]
  by_cases a : i = j
  · simp [a,spot]
  · rw [←basis,ih,show (j == i) = false by simp [Ne.symm a]]
    simp [spot,a]

theorem defaultLabel (outside : v ∉ g) : Free (v::g) (basis g) := by
  intro a
  refine ⟨List.replicate g.length true,by simp [basis],fun n => a (g[n-1]?.getD v),?_⟩
  intro i m
  dsimp only
  rw [offset]
  rcases List.mem_cons.mp m with e|p
  · simp [e,List.idxOf_eq_length outside]
  · have h := List.idxOf_lt_length_iff.mpr p
    simp [List.getElem?_eq_getElem h,List.getElem_idxOf]

end Pinwheel.Collective.Listen
