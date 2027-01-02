import Pinwheel.Collective.CancelResidual

/-! Exact synthesis reduces to a shortest path on sets of pairs. A legal larger step can replace a smaller one. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

def more (xs : List ι) (r d : Seen ι) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r x y → d x y

def noneSeen : Seen ι := fun _ _ => False

def meetsAll (xs : List ι) (f : Request ι) (w : List (Action ι)) :=
  ∀ x y z, Triple xs x y z → f x y z → run w [x,y,z] = [z]

theorem monotone (m : more xs r d) (h : legal xs f r w) : legal xs f d w := by
  rw [residual] at *
  constructor
  · exact fun i a j b ne e => h.pair i a j b ne (mt (m i a j b ne) e)
  intro x y z t e
  apply h.triple x y z t
  obtain ⟨a,b,c,n,l,s⟩ := t
  exact ⟨mt (m x a y b n) e.1,mt (m y b z c s) e.2.1,mt (m z c x a l.symm) e.2.2⟩

theorem superset (h : legal xs f r (u::w)) {v : Action ι} (a : allowed xs f r v)
    (m : more xs (grow r u) (grow r v)) : legal xs f r (v::w) := by
  exact ⟨a,monotone m h.2⟩

theorem initialLaw (d : duels w) :
    legal xs f noneSeen w ↔ Small w xs ∧ meetsAll xs f w := by
  rw [residual]
  constructor
  · intro h
    have a := d.fair.small (xs:=xs) (fun i x j y ne => h.pair i x j y ne id)
      (fun x y z t => (h.triple x y z t ⟨id,id,id⟩).1)
    exact ⟨a,fun x y z t p => (a.winner t).mpr ((h.triple x y z t ⟨id,id,id⟩).2 p)⟩
  rintro ⟨h,e⟩
  exact ⟨fun _ a _ b ne _ => h.hit a b ne,fun x y z t _ =>
    ⟨choice h t,fun m => (h.winner t).mp (e x y z t m)⟩⟩

theorem search (n : Nat) (xs : List ι) (f : Request ι) :
    (∃ w, Small w xs ∧ meetsAll xs f w ∧ w.length ≤ n) ↔
      ∃ w, duels w ∧ legal xs f noneSeen w ∧ w.length ≤ n := by
  classical
  constructor
  · rintro ⟨w,h,c,l⟩
    obtain ⟨d,len,p,_,a⟩ := normalForm h
    refine ⟨_,d,(initialLaw d).mpr ⟨p,?_⟩,by omega⟩
    intro x y z t m
    rw [(a _ t.sub).1,c x y z t m]
  rintro ⟨w,d,k,l⟩
  exact ⟨_,((initialLaw d).mp k).1,((initialLaw d).mp k).2,l⟩

end Pinwheel.Collective.Cancel
