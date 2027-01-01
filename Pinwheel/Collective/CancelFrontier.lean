import Pinwheel.Collective.CancelSchedule
import Pinwheel.Collective.CancelCode

/-! An untouched winning pair keeps all its winning triangles until it is used. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

def frontier (xs : List ι) (w : List (Action ι)) (r : Seen ι) :=
  ∀ x y z, Triple xs x y z → first w x y z → ¬r x y → virgin r x y z

def enabled (xs : List ι) (w : List (Action ι)) (r : Seen ι) (u : Action ι) :=
  ∀ x y z, Triple xs x y z → virgin r x y z → touched u x y → first w x y z

theorem virgin.turn (e : virgin r x y z) : virgin r y z x := by
  exact ⟨e.2.1,e.2.2,e.1⟩

theorem frontier.base (xs : List ι) (w : List (Action ι)) : frontier xs w noneSeen := by
  exact fun _ _ _ _ _ _ => ⟨id,id,id⟩

theorem frontier.step (a : frontier xs w r) (b : allowed xs (first w) r u) :
    frontier xs w (grow r u) := by
  intro x y z t p e
  have c := a x y z t p (fun q => e (.inl q))
  exact virgin_grow.mpr ⟨c,fun q => e (.inr q),(b x y z t c).2.2 p⟩

theorem allowed_iff (h : Small w xs) :
    allowed xs (first w) r u ↔ enabled xs w r u := by
  constructor
  · intro a x y z t e hit
    rcases choice h t with k|k|k
    · exact k
    · exact absurd hit ((a y z x t.rotate e.turn).2.2 k).2
    exact absurd hit ((a z x y t.rotate.rotate e.turn.turn).2.2 k).1
  intro b x y z t e
  have a := b x y z t e
  have c := b y z x t.rotate e.turn
  have d := b z x y t.rotate.rotate e.turn.turn
  exact ⟨fun p => ⟨mt c (a p).excludes.1,mt d (a p).excludes.2⟩,
    fun p => mt d (c p).excludes.1,fun p => ⟨mt c p.excludes.1,mt d p.excludes.2⟩⟩

end Pinwheel.Collective.Cancel
