import Pinwheel.Collective.CancelCounter

/-! A legal path from the empty state remains a path from any larger state. Extract a productive next comparison without guessing. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

def progress (xs : List ι) (r : Seen ι) (u : Action ι) :=
  ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ ¬r x y ∧ touched u x y

theorem skip (a : legal xs f r (u::w)) (m : ¬progress xs r u) : legal xs f r w := by
  apply monotone (r:=grow r u) _ a.2
  intro i hi j hj d e
  rcases e with h|h
  · exact h
  exact Classical.byContradiction (fun e => m ⟨i,hi,j,hj,d,e,h⟩)

theorem finds (a : legal xs f r w) (no : ¬done xs r) :
    ∃ u, allowed xs f r u ∧ progress xs r u := by
  induction w
  · exact absurd a no
  rename_i u w ih
  by_cases m : progress xs r u
  · exact ⟨_,a.1,m⟩
  exact ih (skip a m)

theorem Small.path (h : Small w xs) (r : Seen ι) : legal xs (Cancel.first w) r w := by
  rw [residual]
  exact ⟨fun _ a _ b ne _ => h.hit a b ne,fun _ _ _ d _ => ⟨choice h d,id⟩⟩

theorem noStall [DecidableEq ι] (h : Small w xs) (q : frontier xs w r)
    (no : ¬done xs r) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ ¬r x y ∧ degree xs r x y = score w xs x y := by
  obtain ⟨u,a,x,b,y,c,d,p,t⟩ := finds (h.path r) no
  exact ⟨x,b,y,c,d,p,(testCut h q).mp a x b y c d p t⟩

end Pinwheel.Collective.Cancel
