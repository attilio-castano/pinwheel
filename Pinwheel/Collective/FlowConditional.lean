import Pinwheel.Collective.FlowRosterState

/-! A single independent listener changes the complexity of a permutation.
The first five and last two slots use only the four commands. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

variable [DecidableEq ι]

def controlled (j i : ι) (x : Mask ι) : Mask ι :=
  fun k => x k ^^ (!x j && solo i k)

def select (j i : ι) : List (Cmd ι) :=
  [.question (solo j),.question (solo i),.question everybody]

def arrange (j i : ι) := select j i ++ [.protect (solo i),.wake]
def bridge (j i : ι) : Test ι := ⟨solo j,solo i,true,nobody⟩

def fast (j i : ι) :=
  tape (arrange j i) ++ [(Core.testOp (bridge j i)).emit] ++ tape (commit ι)

theorem selected (c : Covers g) : run g (enroll x) (select j i) = flag x (!x j && x i) := by
  change Core.run g (Core.run g (flag x true) [Core.query (solo j)]) (Core.checkOne i) = _
  rw [Core.ask,Core.check c,solo_seen c,Bool.true_and]

theorem on (c : Covers g) (h : x i = true) (e : x j = false) :
    run g (enroll x) (arrange j i) = showAt x (opposite (solo i)) := by
  rw [arrange,thenDo,selected c,e,h]
  have v : yes g x (fun k => nobody k || x k && !solo i k) everybody = true := by
    exact yes_iff.mpr ⟨i,c i,h,by simp [nobody,solo],rfl⟩
  rw [←restore (s:=run _ _ _)]
  change showAt (view (run g (enroll x) _)).1 (view (run g (enroll x) _)).2 = _
  rw [model c,encoded]
  have u : yes g x nobody (solo i) = true := (solo_seen c).trans h
  simp only [List.foldl_cons,List.foldl_nil,next,u,if_true,v]
  funext k
  by_cases b : x k = true <;> simp [showAt,opposite,nobody,b]

theorem off (c : Covers g) (e : (!x j && x i) = false) :
    run g (enroll x) (arrange j i) = showAt everybody x := by
  rw [arrange,thenDo,selected c,e]
  have b : view (flag x false) = (x,x) := by
    apply Prod.ext <;> funext k <;> cases v : x k <;>
      simp [view,flag,blocked,showAt,everybody,v]
  have v (a : Mask ι) : yes g x x a = false := by simp [←Bool.not_eq_true,yes_iff]; grind
  rw [←restore (s:=run _ _ _),model c,b]
  simp only [List.foldl_cons,List.foldl_nil,next,v,Bool.false_eq_true,if_false]

theorem end_rule (c : Covers g) : finish g (showAt x a)
    ([(Core.testOp (bridge j i)).emit] ++ tape (commit ι)) =
    enroll (fun k => x k && act g x a (bridge j i) k) := by
  rw [finish_append,finish_cons,Core.same,acted]
  change run g (showAt x (act g x a (bridge j i))) (commit ι) = _
  rw [commits,Core.retire c]
  simp [everybody]

theorem act_yes (e : x j = false) :
    act g x (opposite (solo i)) (bridge j i) = opposite (solo i) := by
  have h : yes g x (opposite (solo i)) (solo j) = false := by
    simp [←Bool.not_eq_true,yes_iff,solo]; grind
  simp [act,edit,bridge,h]

theorem act_no (c : Covers g) :
    act g everybody x (bridge j i) = (fun k => x k || !x j && solo i k) := by
  have h : yes g everybody x (solo j) = (!x j) := by
    apply Bool.eq_iff_iff.mpr
    simp [yes_iff,solo,everybody,c _]
  funext k
  cases u : x j <;> simp [act,edit,bridge,h,u]

theorem direct (c : Covers g) : Moves g (enroll x) (fast j i) (enroll (controlled j i x)) := by
  apply ordered_move
  · rw [fast,valid_append,valid_append]
    exact ⟨⟨Core.valid,Core.valid (w:=[Core.testOp (bridge j i)])⟩,Core.valid⟩
  rw [fast,List.append_assoc,finish_append]
  change finish g (run g (enroll x) (arrange j i)) _ = _
  cases e : (!x j && x i)
  · rw [off c e,end_rule c,act_no c]
    congr 1
    funext k
    simp [controlled,solo,everybody]
    grind
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨u,t⟩ := e
  rw [on c t u,end_rule c,act_yes u]
  congr 1
  funext k
  simp [controlled,solo,opposite,u]
  grind

theorem fast_cost : (fast j i).length = 8 := by
  rfl

theorem reversible (v : j ≠ i) : controlled j i (controlled j i x) = x := by
  funext k
  simp [controlled,solo,show (j == i) = false by simp [v]]

end Pinwheel.Collective.Flow.Four
