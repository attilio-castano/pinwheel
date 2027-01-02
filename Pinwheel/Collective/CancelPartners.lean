import Pinwheel.Collective.CancelVerdict

/-! Two distinct members with a common interior date are partners. Both sentinel dates are excluded. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable [DecidableEq ι] {e : Bid ι} {bs cs ds : List (Bid ι)}

def partners (bs : List (Bid ι)) (xs : List ι) (i j : ι) :=
  ∃ pre e post, bs = pre ++ e::post ∧ e.both (left pre xs) = true ∧ names e.l e.r i j

theorem Verdict.pair {d : ι → Nat} (v : Verdict bs xs d) (ne : i ≠ j) :
    partners bs xs i j ↔ 0 < d i ∧ d i ≤ bs.length ∧ d i = d j := by
  constructor
  · rintro ⟨pre,e,post,rfl,h,a⟩
    have p := v.offer pre e post rfl
    have l := (p i).mpr ⟨h,by unfold names at a; grind⟩
    have r := (p j).mpr ⟨h,by unfold names at a; grind⟩
    rw [l,r,List.length_append,List.length_cons]
    omega
  rintro ⟨p,t,eq⟩
  let k := d i - 1
  have len : (bs.take k).length+1 = d i := by rw [List.length_take]; unfold k; omega
  obtain ⟨e,post,r⟩ := List.exists_cons_of_ne_nil
    (show bs.drop k ≠ [] by rw [Ne,List.drop_eq_nil_iff]; unfold k; omega)
  have s := (List.take_append_drop k bs).symm
  rw [r] at s
  have l := (v.offer _ _ _ s i).mp len.symm
  have b := (v.offer _ _ _ s j).mp (eq.symm.trans len.symm)
  exact ⟨_,_,_,s,l.1,by unfold names; grind⟩

theorem singlePartner (a : partners bs xs i j) (b : partners bs xs i x) : j = x := by
  have d (y : ι) (c : partners bs xs i y) : i ≠ y := by
    obtain ⟨_,e,_,_,_,h⟩ := c
    have := e.distinct
    unfold names at h
    grind
  have v := receipt bs xs
  have q := (v.pair (d _ b)).mp b
  obtain ⟨pre,e,post,s,m,n⟩ := a
  have l := (v.offer _ _ _ s i).mpr ⟨m,by unfold names at n; grind⟩
  have t := (v.offer _ _ _ s x).mp (q.2.2.symm.trans l)
  have ne := d _ b
  unfold names at n
  grind

end Pinwheel.Collective.Cancel
