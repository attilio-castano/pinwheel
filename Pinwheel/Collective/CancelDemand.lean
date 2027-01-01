import Pinwheel.Collective.CancelChain

/-! A family of triple requests for which every slot of the upper bound is necessary. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

theorem cost_turn (n : Nat) : worst (n+2) = worst (n+1)+n := by
  simp only [worst,Admit.edges]
  omega

theorem base (ne : x ≠ y) :
    basic [x,y] [single x y] ∧ fullSet [single x y] [x,y] ∧ demand [x,y] [single x y] x y := by
  refine ⟨?_,?_,?_⟩
  · intro u h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨x,by simp,y,by simp,ne,rfl⟩
  · intro i a j b d
    simp at a b
    rw [time,if_pos ((contact ne).mpr (by unfold names; grind))]
    exact Nat.zero_lt_succ _
  intro v all _
  exact all _ (by simp) _ (by simp) ne

theorem demand.extend (d : demand (z::xs) w z y) (h : fullSet w (z::xs))
    (nod : (x::z::xs).Nodup) (p : xs.Perm (ys++[y])) (head : ys++[y] = i::zs) :
    demand (x::z::xs) (Cancel.extend x z (ys++[y]) w) x i := by
  intro v all e
  have a := ramp nod p e head
  have sub := inherit_times h (List.nodup_cons.mp nod).1 p.symm.subset e
  have b := d v (fun i l j r => all i (.tail _ l) j (.tail _ r)) sub
  simp only [List.length_cons] at b ⊢
  rw [cost_turn]
  omega

theorem chain (nod : (x::xs).Nodup) (pos : xs ≠ []) :
    ∃ y ∈ xs, ∃ w, basic (x::xs) w ∧ fullSet w (x::xs) ∧ demand (x::xs) w x y := by
  induction xs generalizing x
  · contradiction
  rename_i z xs ih
  by_cases done : xs = []
  · subst xs
    exact ⟨z,by simp,_,base (by simp at nod; exact nod)⟩
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nod
  obtain ⟨y,m,w,solo,h,d⟩ := ih nd done
  have p : xs.Perm (xs.erase y ++ [y]) :=
    (List.perm_cons_erase m).trans (List.perm_append_comm (l₁ := [y]))
  obtain ⟨i,zs,head⟩ := List.exists_cons_of_ne_nil
    (show xs.erase y ++ [y] ≠ [] by simp)
  have mem : i ∈ xs := p.symm.subset (by rw [head]; simp)
  exact ⟨i,.tail _ mem,_,solo.extend fresh p.symm.subset,h.extend fresh p,
    d.extend h nod p head⟩

end Pinwheel.Collective.Cancel
