import Pinwheel.Collective.FlowCover

/-! Every invisible deletion must have a listener whose first hit is there. -/
namespace Pinwheel.Collective.Flow.Cover

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s t : Phase}
variable {w u v : List (Frame ι)} {x y : Frame ι}
  {l : List (Job ι)} {z : Job ι}

def blind (m : Pair) := if m = yesB then yesA else yesB
def pick (j : Job ι) : Frame ι := (j,blind j.mask)
def base (l : List (Job ι)) := l.map pick

def Needed (g : List ι) (l : List (Job ι)) :=
  ∀ ⦃r j t⦄, l = r ++ j::t → ∃ i ∈ g, spent (base r) i = false ∧ hit (pick j) i = true

theorem exclusive_pick (j : Job ι) : exclusive (pick j).2 := by
  simp [exclusive,pick,blind]
  split <;> decide +kernel

theorem clean : Valid (base l) := by
  intro x h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact exclusive_pick _

theorem source : (base l).map Prod.fst = l := by
  simp [base,List.map_map,Function.comp_def,pick]

theorem no_count (m : Pair) : meets m (blind m) = meets m empty := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem not_first (e : ¬(off s = false ∧ hit x i = true)) :
    hold (advance i s x) = hold (advance i s (x.1,empty)) := by
  cases s
  · by_cases k : off (advance i .live x) = true
    · exact False.elim (e ⟨rfl,k⟩)
    cases q : advance i .live x <;> first | rfl | simp [q] at k; contradiction
  all_goals grind [advance,hold,update,full]

theorem invisible (e : ¬(spent u i = false ∧ hit x i = true)) :
    Same i .live .live (u ++ x::(v++[(z,yesB)])) (u ++ (x.1,empty)::(v++[(z,yesB)])) := by
  exact Same.prepend (Same.next (not_first e) (equal_end (not_first e)))

theorem needed (a : Solves g (l++[z])) : Needed g l := by
  rintro r j t rfl
  apply Classical.byContradiction
  intro n
  let last := base t ++ [(z,yesB)]
  have ok : Valid last := by
    unfold last; rw [valid_append]
    exact ⟨clean,by simp [Valid,exclusive,yesB]⟩
  have b := a (w:=base r ++ pick j::last) (v:=base r ++ (j,empty)::last)
    (by simp [last,source,pick]) (by simp [last,source])
    (by simp [score,pick,no_count])
    (fun i e => invisible (fun x => n ⟨i,e,x⟩))
    (valid_append.mpr ⟨clean,valid_cons.mpr ⟨exclusive_pick _,ok⟩⟩)
  exact ((valid_cons.mp (valid_append.mp b).2).1) rfl

end Pinwheel.Collective.Flow.Cover
