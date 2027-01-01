import Pinwheel.Collective.CancelSweep

/-! Add a new center x. Visit all but the old center z, then continue the old order and put their missing pair last. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def extend (x z : ι) (ys : List ι) (w : List (Action ι)) :=
  sweep x ys ++ (w ++ [single x z])

theorem basic.extend (h : basic (z::xs) w) (fresh : x ∉ z::xs) (sub : ys ⊆ xs) :
    basic (x::z::xs) (Cancel.extend x z ys w) := by
  apply (basic.sweep fresh (List.Subset.trans sub (List.subset_cons_of_subset z
    (List.Subset.refl _)))).concat
  apply (h.more (List.subset_cons_of_subset x (List.Subset.refl _))).concat
  intro u e
  obtain rfl := List.mem_singleton.mp e
  exact ⟨x,by simp,z,by simp,(by simp at fresh; exact fresh.1),rfl⟩

theorem older (h : fullSet w (z::xs)) (fresh : x ∉ z::xs) (sub : ys ⊆ xs)
    (a : i ∈ z::xs) (b : j ∈ z::xs) (ne : i ≠ j) :
    time (extend x z ys w) i j = time w i j + ys.length := by
  have q : x ∉ ys := fun e => fresh (.tail _ (sub e))
  rw [extend,sweep_time q (by grind) (by grind),time_append,if_pos (h _ a _ b ne)]

theorem fullSet.extend (h : fullSet w (z::xs)) (fresh : x ∉ z::xs) (e : xs.Perm ys) :
    fullSet (Cancel.extend x z ys w) (x::z::xs) := by
  have all (k : ι) (m : k ∈ z::xs) : time (Cancel.extend x z ys w) x k <
      (Cancel.extend x z ys w).length := by
    apply before _ (by grind)
    rcases List.mem_cons.mp m with rfl|a
    · simp [Cancel.extend]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,e.subset a,rfl⟩)
  intro i a j b ne
  rcases List.mem_cons.mp a with rfl|a <;> rcases List.mem_cons.mp b with rfl|b
  · contradiction
  · exact all _ b
  · rw [comm]; exact all _ (by assumption)
  rw [older h fresh e.symm.subset a b ne]
  have := h _ a _ b ne
  simp [Cancel.extend,sweep]
  omega

theorem inherit_times (h : fullSet w (z::xs)) (fresh : x ∉ z::xs) (sub : ys ⊆ xs)
    (same : sufficesFor (extend x z ys w) v (x::z::xs)) :
    sufficesFor w v (z::xs) := by
  intro i j k d f
  apply same i j k ⟨.tail _ d.1,.tail _ d.2.1,.tail _ d.2.2.1,d.2.2.2⟩
  obtain ⟨a,b,c,ij,ik,jk⟩ := d
  rw [first,older h fresh sub a b ij,older h fresh sub a c ik,older h fresh sub b c jk]
  exact ⟨Nat.add_lt_add_right f.1 _,Nat.add_lt_add_right f.2 _⟩

end Pinwheel.Collective.Cancel
