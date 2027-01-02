import Pinwheel.Collective.RevivalLive

/-! One-vote inhibition cannot alter an edge and both its endpoints injectively, even with extra initially muted ports. -/
namespace Pinwheel.Collective.Obstruction

open Inhibit (Group Command)
open Revival

variable {ι : Type} [DecidableEq ι] {g : Group ι} {x y : ι} {u : Command ι}
  {w : List (Command ι)}

def pair (x y : ι) : Live ι := fun i => hot x i || hot y i

def different {α : Type} (a b c : α) := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem replies (g : Group ι) (u : Command ι) (x y : ι) :
    reply g u (pair x y) = (reply g u (hot x) || reply g u (hot y)) := by
  apply Bool.eq_iff_iff.mpr
  simp [reply,pair,hot]
  grind

theorem singleton (hx : x ∈ g) (data : u.data = true) :
    act g u (hot x) =
      if reply g u (hot x) && u.drop x then empty else hot x := by
  funext i
  simp only [act,data,membership hx,Bool.true_and,if_true]
  by_cases e : i = x <;> cases h : reply g u (hot x) <;> cases d : u.drop x <;>
    simp [hot,empty,e,d]

theorem alive (hx : x ∈ g) :
    g.any (pair x y) = true := by
  apply List.any_eq_true.mpr
  exact ⟨x,hx,by simp [pair,hot]⟩

theorem both (hx : x ∈ g) (data : u.data = true) (y : ι) :
    act g u (pair x y) =
      if reply g u (hot x) || reply g u (hot y) then
        if u.drop x then if u.drop y then empty else hot y
        else if u.drop y then hot x else pair x y
      else pair x y := by
  simp only [act,data,alive hx,Bool.true_and,if_true,replies]
  split
  · funext i
    split <;> split <;> simp [hot,pair,empty] <;> grind
  rfl

theorem rigid (hx : x ∈ g) (hy : y ∈ g)
    (sep : different (act g u (hot x)) (act g u (hot y)) (act g u (pair x y))) :
    act g u (hot x) = hot x ∧ act g u (hot y) = hot y ∧
    act g u (pair x y) = pair x y := by
  by_cases data : u.data = true
  · rw [singleton hx data,singleton hy data,both hx data] at sep ⊢
    unfold different at sep
    grind
  simp [act,data,different] at sep

theorem frozen (hx : x ∈ g) (hy : y ∈ g)
    (sep : different (run g (hot x) w) (run g (hot y) w) (run g (pair x y) w)) :
    run g (hot x) w = hot x ∧ run g (hot y) w = hot y ∧
    run g (pair x y) w = pair x y := by
  induction w
  · exact ⟨rfl,rfl,rfl⟩
  rename_i u w ih
  simp only [run] at sep ⊢
  have h := rigid (u:=u) hx hy (by unfold different at *; grind)
  rw [h.1,h.2.1,h.2.2] at sep ⊢
  exact ih sep

theorem cannot (hx : x ∈ g) (hy : y ∈ g) (ne : x ≠ y)
    (left : run g (hot x) w = hot x) (right : run g (hot y) w = hot y) :
    run g (pair x y) w ≠ empty := by
  intro none
  have dx : hot x ≠ (empty : Live ι) := by
    intro e
    simpa [hot,empty] using congrFun e x
  have dy : hot y ≠ (empty : Live ι) := by
    intro e
    simpa [hot,empty] using congrFun e y
  have h := frozen (w:=w) hx hy (by rw [left,right,none]; exact ⟨fun e => ne (inject e),dx,dy⟩)
  have a := congrFun (none.symm.trans h.2.2) x
  simp [empty,pair,hot] at a

end Pinwheel.Collective.Obstruction
