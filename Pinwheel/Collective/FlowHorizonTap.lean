import Pinwheel.Collective.FlowHorizonExact
import Pinwheel.Collective.FlowTap

/-! A passive log for an arbitrary interaction with compatible markers.
Choose any subcollection of the positions, possibly with repetitions. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
open Screen (Mask nobody everybody enroll)

variable {ι : Type} {g : List ι} {x : Mask ι} {t k j : Nat} {v : ι → Offer}
  {l : List (ι → Offer)} {s : Pool (ι ⊕ Address t)}
  {i : ι} {a : Address t} {b : Bool}

variable {o : Type} {w : List (Action ι)} {bs : List Pair} {r : Report ι}
  {f : o → Address t} {j' : o} {h : List o} {z : Pool ι}

/-- Keep both until the last slot. That slot has no B vote and no B renewal. -/
def Aligned : List (Action ι) → List Pair → Prop
  | [], [] => True
  | a::w, y::ys => a.keep = retain (!ys.isEmpty) ∧
      active y (!ys.isEmpty) = y ∧ Aligned w ys
  | _, _ => False

def panel (f : o → Address t) (k : Nat) (i : o) :=
  listen (side (f i)) (pos (f i)) k

theorem Aligned.followed (a : Aligned w bs) (s : Phase) :
    hold (follow s (Tap.contacts (panel f) j' k w bs)) =
      cell (side (f j')) (pos (f j')) k (hold s) bs := by
  induction w generalizing bs k s
  · cases bs
    · rfl
    contradiction
  rename_i u w ih
  cases bs
  · contradiction
  rename_i y ys
  rw [Aligned] at a
  rw [Tap.contacts,follow,ih a.2.2,cell,a.1,a.2.1]
  rw [(ordered_iff _ _ _).mpr (by simp [Flow.ordered,retain])]
  rfl

theorem monitor (p : Realizes g z w r) (a : Aligned w r.words) (f : o → Address t) :
    Moves (Tap.group g h) (Sum.elim z (fun _ => .ready)) (Tap.code (panel f) 0 w)
      (Sum.elim r.finish (fun j => bitState (reading t (snapshot r.words) (f j)))) := by
  refine ⟨_,Tap.realizes p,?_⟩
  funext j
  cases j
  · rfl
  rename_i j
  simp only [Tap.result,Sum.elim_inr,a.followed,show hold .live = .ready by rfl]
  have e := record (d:=side (f j)) (i:=pos (f j)) (k:=0) (xs:=r.words)
  rw [Nat.zero_add] at e
  rw [e]
  cases f j <;> simp [side,pos,reading,held,sample,bitState] <;> grind

end Pinwheel.Collective.Flow.Horizon
