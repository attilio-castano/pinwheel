import Pinwheel.Collective.FlowCoverBlind

/-! Each earlier job strictly increases the number of occupied sites. -/
namespace Pinwheel.Collective.Flow.Cover

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s t : Phase}
variable {w u v : List (Frame ι)} {x y : Frame ι}
  {l : List (Job ι)} {z : Job ι}
variable {r t : List (Job ι)} {j : Job ι}

def paid (g : List ι) (l : List (Job ι)) := g.filter (spent (base l))

theorem active_inc : (paid g r).Sublist (paid g (r++[j])) := by
  have e : (paid g (r++[j])).filter (spent (base r)) = paid g r := by
    rw [paid,paid,List.filter_filter]
    congr 1
    funext i
    simp [base,more]
    exact Or.inl
  rw [←e]
  exact List.filter_sublist

theorem strict (a : Needed g (r ++ j::t)) :
    (paid g r).length < (paid g (r++[j])).length := by
  obtain ⟨i,h,e,y⟩ := a rfl
  apply Nat.lt_of_not_ge
  intro u
  have k := active_inc.eq_of_length_le u
  have p : i ∈ paid g (r++[j]) := by
    apply List.mem_filter.mpr
    exact ⟨h,by simp [base,more,y]⟩
  rw [←k] at p
  have w := (List.mem_filter.mp p).2
  rw [e] at w
  contradiction

theorem distinct (a : Needed g (r++t)) :
    (paid g r).length + t.length ≤ (paid g (r++t)).length := by
  induction t generalizing r
  · simp
  rename_i j t ih
  have e := strict a
  have h : Needed g ((r++[j])++t) := by simpa using a
  have u := ih h
  simp only [List.append_assoc,List.singleton_append] at u
  rw [List.length_cons]
  omega

theorem spent_bound (a : Solves g (l++[z])) :
    l.length ≤ (paid g l).length := by
  have h := distinct (r:=[]) (t:=l) (g:=g) (by simpa using needed a)
  simp only [List.nil_append] at h
  omega

end Pinwheel.Collective.Flow.Cover
