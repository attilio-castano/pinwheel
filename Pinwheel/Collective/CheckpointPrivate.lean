import Pinwheel.Collective.CheckpointIndex

/-! At a listener, an optional supplier seal changes neither the relay fee nor the residual pass bit. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member Column)
open Duplex (play initial Action next)
open Coincidence (Poll uses)
open Assignment (Roles)
variable {ι : Type} {g : List ι} {i : ι} {c o a : Field ι} {qs : List (Poll ι)}
  {us : List (Column ι)} {usq : List (ι → List Test)} {b locked : Bool}
  {w : List (Action ι)} {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))}

def prefixOf (locked : Bool) (c o a : Field ι) (rs : List (List (Entry ι))) :=
  if locked then sealedTape c o a rs else tape c o a rs

def debit (g : List ι) (w : List (Action ι)) (qs : List (Poll ι)) :=
  let x := play g initial w
  Inhibit.plus x.relayHits (Coincidence.extraR (awake x.finish) qs)

theorem sealFree (z : Roles g c o) (m : Member g o i) :
    let x := assembled g c o a rs
    let y := play g initial (prefixOf locked c o a rs)
    y.relayHits i = x.relayHits i ∧ awake y.finish i = awake x.finish i := by
  cases locked
  · exact ⟨rfl,rfl⟩
  have h := z.apart _ m.1 m.2
  have u := coverRemains (a:=a) (rs:=rs) z
  have e : Duplex.offers (sealAll c o) (assembled g c o a rs).finish i = .silent := by
    simp [Duplex.offers,Duplex.state,sealAll,m.2]
  unfold assembled at u e ⊢
  simp only [prefixOf,if_true,sealedTape,Duplex.concat,Duplex.chain,Inhibit.plus]
  simp only [play,Duplex.payR,e,lock u,h]
  simp

theorem privateCost (z : Roles g c o) (m : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (slots rs)) :
    debit g (prefixOf locked c o a rs) qs i = 1+due (status g c a d f rs i) (uses qs i) := by
  obtain ⟨p,v⟩ := sealFree (locked:=locked) (a:=a) (rs:=rs) z m
  have r := (finalState (a:=a) z m fit e).2.1
  have b := awakeAt (a:=a) z m fit e
  simp only [debit,Inhibit.plus,Coincidence.extraR,p,v,r,b,passes,due,Nat.add_assoc]

end Pinwheel.Collective.Checkpoint
