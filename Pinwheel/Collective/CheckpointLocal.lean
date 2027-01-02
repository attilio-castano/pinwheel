import Pinwheel.Collective.CheckpointShield

/-! A local description and the two absorbing cases inside one row. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def saw (g : List ι) (c o : Field ι) (t : States ι) (q : Entry ι) :=
  (vote g (action c o (some q)) t).right

def advanceTo (g : List ι) (c o : Field ι) (t : States ι) (q : Entry ι) :=
  change g c o t (some q)

def phase (t : States ι) (i : ι) (b : Bool) :=
  if b then Live t i else Early t i

def Outcome (x : Duplex.Summary ι) (i : ι) (n : Nat) (r : Result) :=
  phase x.finish i r.pass ∧ x.relayHits i = r.paid ∧
  x.detectorHits i + r.unspent = n

theorem hearStep : heard g c o t (q::ps) =
    saw g c o t q :: heard g c o (advanceTo g c o t q) ps := by
  rfl

theorem firstStep :
    let y := first g c o (advanceTo g c o t q) ps
    let x := first g c o t (q::ps)
    x.finish = y.finish ∧
    x.relayHits i = (offers (action c o (some q)) t i != .silent).toNat + y.relayHits i ∧
    x.detectorHits i = (off (advanceTo g c o t q i)).toNat + y.detectorHits i := by
  exact ⟨rfl,rfl,rfl⟩

theorem commandStep (z : Roles g c o) (l : Linked g c o s t) (hi : Member g o i)
    (openAt : Live t i) : advanceTo g c o t q i =
    if q.stop i then .a4 else if saw g c o t q && q.pulse.test i then .b6 else .live := by
  unfold advanceTo change next saw
  rw [show t i = .live from openAt,Duplex.update,covered z l]
  simp only [action,hi.2,if_true,Bool.true_and]
  rfl

theorem pay (hi : Member g o i) (openAt : Live t i) :
    (offers (action c o (some q)) t i != .silent).toNat = (q.pulse.marked i).toNat := by
  exact Assignment.charge (q:=q.pulse) hi openAt

theorem lost (h : Late t i) : Late (advanceTo g c o t q) i := by
  rcases h with v|v <;> simp [Late,advanceTo,change,next,Duplex.update,v,action,
    Assignment.tap,full] <;> grind

theorem doneRow (no : c i = false) (h : Live t i ∨ Late t i) :
    Outcome (first g c o t []) i 1 ⟨true,0,1⟩ := by
  have a := Assignment.release (g:=g) no h
  refine ⟨a,?_,?_⟩
  · change (offers (retire c) t i != .silent).toNat + 0 = 0
    rw [Assignment.quiet no]
    rfl
  · change (off (next g (retire c) t i)).toNat + 0 + 1 = 1
    rw [show next g (retire c) t i = .live from a]
    rfl

theorem muted (no : c i = false) (h : Late t i) :
    Outcome (first g c o t ps) i (ps.length+1) ⟨true,0,1⟩ := by
  induction ps generalizing t
  · exact doneRow no (.inr h)
  rename_i q ps ih
  have a := lost (g:=g) (c:=c) (o:=o) (q:=q) h
  obtain ⟨w,r,d⟩ := ih a
  obtain ⟨f,u,v⟩ := firstStep (g:=g) (c:=c) (o:=o) (t:=t) (q:=q) (ps:=ps) (i:=i)
  refine ⟨w,?_,?_⟩
  · rw [u,r]
    simp [offers,Duplex.state,Assignment.lateOff h]
  · rw [v,Assignment.lateOff a,List.length_cons]
    rw [Nat.add_assoc,d,Nat.add_comm]
    rfl

end Pinwheel.Collective.Checkpoint
