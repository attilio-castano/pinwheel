import Pinwheel.Collective.CheckpointSurvivors

/-! An unconditional A from the cover gives every supplier an absorbing state without another relay fee. -/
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

def sealAll (c o : Field ι) : Action ι :=
  ⟨fun i => if c i || o i then .silent else .left,fun i => ⟨c i,false⟩,full⟩

def coveredAt (g : List ι) (c o : Field ι) (s : States ι) :=
  ∃ j ∈ g, c j = false ∧ o j = false ∧ Live s j

theorem coverRemains (z : Roles g c o) : coveredAt g c o (assembled g c o a rs).finish := by
  have e := (shield (es:=circuit rs) z (Assignment.linked (a:=a))).linked
  obtain ⟨j,m,b,q⟩ := z.cover
  refine ⟨j,m,b,q,?_⟩
  exact (e.original j m q).trans (e.cover j m b)

theorem certain (e : coveredAt g c o s) : vote g (sealAll c o) s = ⟨true,false⟩ := by
  obtain ⟨j,m,b,q,h⟩ := e
  simp only [vote,Pair.mk.injEq,List.any_eq_true,beq_iff_eq,List.any_eq_false]
  constructor
  · exact ⟨j,m,by simp [offers,Duplex.state,sealAll,show s j = .live from h,off,b,q]⟩
  intro i _
  simp [offers,Duplex.state,sealAll]
  grind

theorem lock (e : coveredAt g c o s) :
    awake (next g (sealAll c o) s) i = (awake s i && !c i) := by
  simp only [awake,next,certain e]
  cases s i <;> cases h : c i <;> simp [off,sealAll,full,Duplex.update,h] <;> rfl

end Pinwheel.Collective.Checkpoint
