import Pinwheel.Collective.FlowConjoin

/-! Use the final question's own speakers as the memory of every prior success.
The first question may even overlap the pivot. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x l a b p d u v : Mask ι}
  {t : Test ι} {w : List (Test ι)} {as : List (Mask ι)} {z : Bool}

def Outside (p b : Mask ι) := ∀ i, b i = true → p i = false
def ApartFrom (p : Mask ι) (as : List (Mask ι)) := ∀ b ∈ as, Outside p b

def checks (as : List (Mask ι)) : List (Test ι) :=
  as.map fun b => test b nobody

def pivot (a p d : Mask ι) (as : List (Mask ι)) (u v : Mask ι := nobody) :=
  test a p u :: (checks as ++
    [test p p v,test p everybody,test everybody d])

theorem unblocked (h : Outside p b) : yes g x (signal z p) b = seen g x b := by
  apply Bool.eq_iff_iff.mpr
  rw [yes_iff,seen_iff]
  constructor
  · rintro ⟨i,m,q,_,l⟩
    exact ⟨i,m,q,l⟩
  rintro ⟨i,m,q,l⟩
  exact ⟨i,m,q,by cases z <;> first | rfl | exact h i l,l⟩

theorem retain (h : Outside p b) :
    act g x (signal z p) (test b nobody) = signal (z && seen g x b) p := by
  rw [act,show (test b nobody).fromSet = b by rfl,unblocked h]
  funext i
  cases z <;> cases e : seen g x b <;> simp [edit,signal,nobody,test]

theorem streak (h : ApartFrom p as) :
    walk g x (signal z p) (checks as) = signal (z && as.all (seen g x)) p := by
  induction as generalizing z
  · simp [walk,checks]
  rename_i i as ih
  change walk _ _ _ (test i nobody :: checks as) = _
  rw [walk_cons,retain (h _ List.mem_cons_self),ih fun b m => h b (List.mem_cons_of_mem _ m)]
  rw [Bool.and_assoc,List.all_cons]

theorem recover : act g x (act g x (signal z p) (test p p v)) (test p everybody) =
    signal (z && seen g x p) everybody := by
  have a : act g x (signal z p) (test p p v) = signal ((!z) && seen g x p) p := by
    simpa using (forward (g:=g) (x:=x) (a:=p) (d:=p) (u:=v) (z:=!z))
  rw [a]
  have b := forward (g:=g) (x:=x) (a:=p) (d:=everybody) (u:=nobody) (z:=!(!z && seen g x p))
  simp only [Bool.not_not] at b
  rw [b]
  cases z <;> cases seen g x p <;> rfl

theorem tight (h : ApartFrom p as) : Routes g (a::(as++[p])) (pivot a p d as u v) d := by
  intro y e ne
  rw [pivot,List.headD_cons,walk_cons,forward,walk_append,streak h]
  rw [walk_cons,walk_cons,walk_cons,recover,invert ne]
  simp [walk,List.all_append,Bool.and_assoc]

theorem tight_length : (pivot a p d as u v).length = (a::(as++[p])).length+2 := by
  simp [pivot,checks]

end Pinwheel.Collective.Flow.Screen
