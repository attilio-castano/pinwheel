import Pinwheel.Collective.CheckpointReuse

/-! Read eligibility twice per slot. Each port may use only one contact. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}

structure Poll (ι : Type) where
  who : ι → Offer
  select : Pair

variable {q : Poll ι} {qs : List (Poll ι)}

def ask (q : Poll ι) : Action ι := ⟨q.who,fun _ => empty,full⟩

def bank (g : List ι) (a : Field ι) (q : Poll ι) (v : Offer) :=
  g.any (fun i => a i && q.who i == v)

def both (g : List ι) (a : Field ι) (q : Poll ι) : Pair :=
  ⟨bank g a q .left, bank g a q .right⟩

def pass (g : List ι) (a : Field ι) (q : Poll ι) := Duplex.meets q.select (both g a q)

def active (g : List ι) (a : Field ι) (qs : List (Poll ι)) :=
  qs.countP (pass g a)

def uses (qs : List (Poll ι)) (i : ι) := qs.countP (fun q => q.who i != .silent)

theorem fixed : awake (next g (ask q) s) = awake s := by
  funext i
  simp only [awake,next,ask]
  cases s i <;> simp [Duplex.update,off,full,empty] <;> split <;> rfl

theorem received {v : Offer} (e : v ≠ .silent) :
    (offers (ask q) s i == v) = (awake s i && q.who i == v) := by
  by_cases b : off (s i) = true <;> simp [offers,Duplex.state,awake,ask,b,Ne.symm e]

theorem heard : vote g (ask q) s = both g (awake s) q := by
  have l (i : ι) := received (i:=i) (s:=s) (q:=q) (v:=.left) (by decide)
  have r (i : ι) := received (i:=i) (s:=s) (q:=q) (v:=.right) (by decide)
  simp only [vote,both,bank,l,r]

theorem paid :
    (offers (ask q) s i != .silent) = (awake s i && q.who i != .silent) := by
  by_cases b : off (s i) = true <;> simp [offers,Duplex.state,awake,ask,b]

theorem summary : (play g s (qs.map ask)).words = qs.map (both g (awake s)) ∧
    awake (play g s (qs.map ask)).finish = awake s := by
  induction qs generalizing s
  · exact ⟨rfl,rfl⟩
  rename_i p ps ih
  obtain ⟨t,b⟩ := ih (s:=next g (ask p) s)
  simp only [List.map_cons,play,t,b,fixed,heard,and_self]

end Pinwheel.Collective.Coincidence
