import Pinwheel.Collective.CancelGraph

/-! The graph projection follows the guard trace. Only the initial membership and full renewal are assumed. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

theorem joined (h : present g s xs) (u : Action ι) :
    Duplex.vote g u s = ⟨xs.any (fun i => u.offer i == .left), xs.any (fun i => u.offer i == .right)⟩ := by
  unfold Duplex.vote
  congr 1 <;> apply Bool.eq_iff_iff.mpr
  all_goals unfold present at h
  all_goals simp [Duplex.offers,Duplex.state,h,free]
  all_goals grind

theorem renewed (p : Duplex.Phase) (f d : Pair) :
    (!Duplex.off (Duplex.update p f full d)) =
      (!Duplex.off p && !(f.left && d.left || f.right && d.right)) := by
  rcases f with ⟨a,b⟩
  rcases d with ⟨x,y⟩
  cases p <;> cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem less (u : Action ι) (xs : List ι) (j : ι) :
    xs.any (fun i => arrow u i j) =
      (xs.any (fun i => u.offer i == .left) && (u.drop j).left ||
       xs.any (fun i => u.offer i == .right) && (u.drop j).right) := by
  have e (i : ι) : arrow u i j =
      ((u.offer i == .left && (u.drop j).left) || (u.offer i == .right && (u.drop j).right)) := by
    unfold arrow
    cases u.offer i <;> simp [veto]
  apply Bool.eq_iff_iff.mpr
  simp [e]
  grind

theorem present.stage (h : present g s xs) (renew : u.keep = full) :
    present g (Duplex.next g u s) (Cancel.stage u xs) := by
  intro j
  rw [Cancel.stage,List.mem_filter,h,keep,less]
  simp only [free,Duplex.next,renew,renewed,joined h,Bool.and_eq_true]
  exact and_assoc

theorem present.play (h : present g s xs) (renew : held w) :
    present g (Duplex.play g s w).finish (run w xs) := by
  induction w generalizing xs s
  · exact h
  rename_i u w ih
  exact ih (h.stage (renew u (.head _))) (fun v hv => renew v (.tail _ hv))

end Pinwheel.Collective.Cancel
