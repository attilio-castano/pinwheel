import Pinwheel.Collective.CheckpointSeal

/-! Every passing listener can still answer. No provider needs to know whether it won. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}
variable {flags : List (Field ι)} {picks : ι → Bool}
variable {w : List (Action ι)}

def protect (c o : Field ι) (flags : List (Field ι)) := sealAll c o :: flags.map announce

theorem held (h : c i = true) (e : coveredAt g c o s) :
    let x := play g s (protect c o flags)
    x.relayHits i = 0 ∧ x.detectorHits i = flags.length+1 := by
  have a : awake (next g (sealAll c o) s) i = false := by simp [lock e,h]
  have b : off (next g (sealAll c o) s i) = true := by simpa [awake] using a
  have u : offers (sealAll c o) s i = .silent := by
    simp [offers,Duplex.state,sealAll,h]
  simp [protect,play,Duplex.payR,Duplex.payD,u,relay,detector,extraR,extraD,a,b,Nat.add_comm]

theorem after (z : Roles g c o) (e : coveredAt g c o s) (q : Dedicated g o flags) :
    yeses g (awake (next g (sealAll c o) s)) flags = yeses g (awake s) flags := by
  apply List.map_eq_map_iff.mpr
  intro p m
  apply Bool.eq_iff_iff.mpr
  simp only [speak,List.any_eq_true,Bool.and_eq_true,lock e]
  constructor
  · rintro ⟨i,h,⟨b,_⟩,t⟩
    exact ⟨i,h,b,t⟩
  rintro ⟨i,h,b,t⟩
  exact ⟨i,h,⟨b,by simp [z.apart i h (q p m i h t)]⟩,t⟩

theorem protectedFees (h : c i = true) (e : coveredAt g c o (play g initial w).finish) :
    let p := w ++ protect c o flags
    p.length - Standings.rLeft g p i = w.length - Standings.rLeft g w i ∧
    Standings.dLeft g p i = Standings.dLeft g w i := by
  obtain ⟨r,d⟩ := held (flags:=flags) h e
  have a := (Duplex.price g initial w i).1
  have u : (protect c o flags).length = flags.length+1 := by simp [protect]
  simp only [Standings.rLeft,Standings.dLeft,Duplex.concat,Duplex.chain,Inhibit.plus,r,d,
    List.length_append,u]
  omega

theorem unchanged (z : Roles g c o) (hi : Member g c i) :
    let w := tape c o a rs
    let p := w ++ protect c o flags
    p.length - Standings.rLeft g p i = w.length - Standings.rLeft g w i ∧
    Standings.dLeft g p i = Standings.dLeft g w i := by
  exact protectedFees hi.2 (coverRemains z)

end Pinwheel.Collective.Checkpoint
