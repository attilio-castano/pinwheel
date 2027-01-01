import Pinwheel.Collective.CheckpointLocal

/-! An early stop wins even against a simultaneous selected bit. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def receipt (i : ι) (ps : List (Entry ι)) (x : Nat) :=
  row (ps.map (command i)) (Listen.encode ps.length x)

theorem read (z : Roles g c o) (hi : Member g o i) (l : Linked g c o s t)
    (h : Live t i) : Outcome (first g c o t ps) i (ps.length+1)
      (row (ps.map (command i)) (heard g c o t ps)) := by
  have no := z.apart i hi.1 hi.2
  induction ps generalizing s t
  · exact doneRow no (.inl h)
  rename_i q ps ih
  obtain ⟨a,u,v⟩ := firstStep (g:=g) (c:=c) (o:=o) (t:=t) (q:=q) (ps:=ps) (i:=i)
  have w := commandStep (q:=q) z l hi h
  rw [hearStep,List.map_cons,row,Outcome,List.length_cons,a,u,v,pay hi h]
  simp only [command,List.headD_cons,List.tail_cons]
  by_cases e : q.stop i = true
  · simp only [e,if_true] at w ⊢
    have y : Early (advanceTo g c o t q) i := .inl w
    obtain ⟨b,r,d⟩ := silence (es:=round ps) (g:=g) (c:=c) (o:=o) y
    rw [Standings.earlyOff y,first,r,d]
    exact ⟨b,rfl,by simp [round,Nat.add_comm]⟩
  simp only [Bool.eq_false_iff.mpr e,Bool.false_eq_true,if_false] at w ⊢
  by_cases m : (saw g c o t q && q.pulse.test i) = true
  · simp only [m,if_true] at w ⊢
    have y : Late (advanceTo g c o t q) i := .inl w
    obtain ⟨b,r,d⟩ := muted (ps:=ps) (g:=g) (o:=o) no y
    rw [Assignment.lateOff y,r,Nat.add_assoc,d,Nat.add_comm true.toNat]
    exact ⟨b,rfl,rfl⟩
  simp only [Bool.eq_false_iff.mpr m,Bool.false_eq_true,if_false] at w ⊢
  obtain ⟨b,r,d⟩ := ih (t:=advanceTo g c o t q) (advance (p:=some q) z l) w
  rw [r,w]
  refine ⟨b,rfl,?_⟩
  simp only [enter,show (off .live).toNat = 0 from rfl,Nat.zero_add]
  rw [Nat.add_comm 1,←Nat.add_assoc,d]

theorem price (z : Roles g c o) (hi : Member g o i) (l : Linked g c o s t)
    (h : Live t i) (r : Standings.Table g c s f zs) (e : Standings.Same d f (keys ps)) :
    Outcome (first g c o t ps) i (d+1) (receipt i ps (zs.headD 0)) := by
  have v := read (ps:=ps) z hi l h
  rw [actual z l r e] at v
  have u : ps.length = d := by simpa [keys] using e.1
  rw [u] at v
  simpa only [receipt,u] using v

end Pinwheel.Collective.Checkpoint
