import Pinwheel.Collective.DuplexPolicy

/-! The difference of entry and exit counts telescopes. Voluntary silence is a local accumulator. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}

def quietAt (u : Action ι) (s : States ι) (i : ι) :=
  (!off (s i) && u.offer i == .silent).toNat

def cost (g : Group ι) (s : States ι) : List (Action ι) → Counter ι
  | [] => fun _ => 0
  | u::w => fun i => quietAt u s i + cost g (next g u s) w i

theorem one (u : Action ι) (s : States ι) (i : ι) :
    (offers u s i != .silent).toNat + quietAt u s i + (off (s i)).toNat = 1 := by
  simp only [offers,Duplex.state,quietAt]
  cases off (s i) <;> cases u.offer i <;> rfl

theorem telescope (g : Group ι) (s : States ι) (w : List (Action ι)) (i : ι) :
    let d := play g s w
    d.relayHits i + d.detectorHits i + cost g s w i + (off (s i)).toNat =
      w.length + (off (d.finish i)).toNat := by
  induction w generalizing s
  · rfl
  rename_i u w ih
  have a := ih (next g u s)
  have b := one u s i
  simp only [play,payR,payD,cost,List.length_cons] at *
  omega

theorem append (g : Group ι) (s : States ι) (w v : List (Action ι)) (i : ι) :
    cost g s (w++v) i = cost g s w i + cost g (play g s w).finish v i := by
  induction w generalizing s
  · simp [cost,play]
  rename_i u w ih
  simp only [List.cons_append,cost,play,ih,Nat.add_assoc]

theorem readCost (g : Group ι) (w : List (Action ι)) (i : ι) :
    let d := play g initial w
    (w.length - d.relayHits i) + (w.length - d.detectorHits i) +
      (off (d.finish i)).toNat = w.length + cost g initial w i := by
  have a := telescope g initial w i
  have b := Duplex.price g initial w i
  have e : (off (initial (ι:=ι) i)).toNat = 0 := rfl
  dsimp only at a ⊢
  omega

end Pinwheel.Collective.Standings
