import Pinwheel.Collective.CoincidenceSpare

/-! The spare side tells whether there are more distinct keys beyond the sorted prefix. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}
open Checkpoint (Dedicated speak yeses count)
variable {ps : List (Field ι)}
open Standings (Live Table Active Aligned roster)
open Assignment (Roles)
open Checkpoint (assembled tape standard slots Entry)
variable {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))} {zs : List Nat}

theorem original (z : Roles g c o) (hi : Member g c i) :
    (assembled g c o a rs).finish i = (play g initial (standard c a rs)).finish i := by
  have h := (Checkpoint.shield (es:=Checkpoint.circuit rs) z (Assignment.linked (a:=a))).linked
  have v := h.original i hi.1 (z.native hi)
  unfold Checkpoint.base at v
  rw [Checkpoint.plain] at v
  exact v

theorem lateSide (z : Roles g c o) (q : ∀ i ∈ g, p i = true → o i = true) :
    (both g (awake (assembled g c o a rs).finish) (borrow c p)).right = true ↔
      Active g c (play g initial (standard c a rs)).finish := by
  simp only [both,bank,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨i,m,v,r⟩
    have h : Member g c i := ⟨m,by simp [borrow] at r; grind⟩
    rw [awake,original z h] at v
    exact ⟨i,h,by simpa [off,Live] using v⟩
  rintro ⟨i,h,v⟩
  have t : p i ≠ true := fun u => Bool.false_ne_true ((z.native h).symm.trans (q _ h.1 u))
  refine ⟨i,h.1,?_,by simp [borrow,t,h.2]⟩
  rw [awake,original z h,show (play g initial (standard c a rs)).finish i = .live from v]
  rfl

theorem surplus (z : Roles g c o) (q : ∀ i ∈ g, p i = true → o i = true)
    (fit : ∀ i, f i < 2^d) (e : Aligned d f (slots rs)) :
    (both g (awake (assembled g c o a rs).finish) (borrow c p)).right = true ↔
      rs.length < (roster g c a d f).length := by
  rw [lateSide z q]
  have h : Table g c (play g initial (standard c a rs)).finish f
      ((roster g c a d f).drop rs.length) := by
    have v := (Standings.loaded (g:=g) (c:=c) (a:=a) fit).residual e
    rw [slots,List.length_map] at v
    exact v
  rw [←Nat.sub_pos_iff_lt,←List.length_drop]
  generalize ((roster g c a d f).drop rs.length) = xs at h ⊢
  cases xs
  · simp [h.absent]
  simp [h.on]

end Pinwheel.Collective.Coincidence
