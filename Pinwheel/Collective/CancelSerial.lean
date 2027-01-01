import Pinwheel.Collective.CancelRanking

/-! Recover a priority order from triple choices. The remaining priority orders are undisturbed. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

open Rounds (fact)
open Pointer (permute choices positive)

theorem fullSet.sweep (h : fullSet w xs) (fresh : x ∉ xs) (p : ys.Perm xs) :
    fullSet (Cancel.sweep x ys ++ w) (x::xs) := by
  have done (i : ι) (m : i ∈ xs) : time (Cancel.sweep x ys ++ w) x i < (Cancel.sweep x ys ++ w).length := by
    apply before _ (by grind)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,p.symm.subset m,rfl⟩)
  intro i a j b d
  rcases List.mem_cons.mp a with rfl|a <;> rcases List.mem_cons.mp b with rfl|b
  · contradiction
  · exact done _ b
  · rw [comm]; exact done _ (by assumption)
  rw [sweep_time (mt (fun e => p.subset e) fresh) (by grind) (by grind)]
  have := h _ a _ b d
  simp only [List.length_append,Cancel.sweep,List.length_map]
  omega

theorem outer (nod : (x::xs).Nodup) (a : ys.Perm xs) (b : zs.Perm xs)
    (p : same (sweep x ys ++ w) (sweep x zs ++ v) (x::xs)) : ys = zs := by
  have one := (a.symm.cons x).nodup nod
  have two := (b.symm.cons x).nodup nod
  have q := carry one (a.cons x).subset (advance one w) (fun i j k t => (p i j k t).mp)
  refine List.Perm.eq_of_pairwise ?_ q (advance two v) (a.trans b.symm)
  intro i j _ _ ij ji
  exact absurd ij.1 (Nat.not_lt_of_le (Nat.le_of_lt ji.1))

theorem inner (fresh : x ∉ xs) (a : ys.Perm xs) (b : zs.Perm xs)
    (p : same (sweep x ys ++ w) (sweep x zs ++ v) (x::xs)) : same w v xs := by
  intro i j k t
  have z := p i j k ⟨.tail _ t.1,.tail _ t.2.1,.tail _ t.2.2.1,t.2.2.2⟩
  have back (v : List (Action ι)) (ys : List ι) (r : ys.Perm xs) :
      first (sweep x ys ++ v) i j k ↔ first v i j k := by
    have d : x ∉ ys := mt (fun e => r.subset e) fresh
    obtain ⟨l,m,n,_⟩ := t
    have i' : i ≠ x := by grind
    have j' : j ≠ x := by grind
    have k' : k ≠ x := by grind
    simp only [first,sweep_time d i' j',sweep_time d i' k',sweep_time d j' k',Nat.add_lt_add_iff_right]
  exact (back _ _ a).symm.trans (z.trans (back _ _ b))

end Pinwheel.Collective.Cancel
