import Pinwheel.Collective.CheckpointResult

/-! Permit a listener to take the early contact in a comparison. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}

structure Entry (ι : Type) where
  pulse : Pulse ι
  stop : Field ι

variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def old : Option (Entry ι) → Assignment.Event ι
  | some q => .compare q.pulse
  | none => .leave

def action (c o : Field ι) : Option (Entry ι) → Action ι
  | none => retire c
  | some q =>
    let u := Assignment.tap c o q.pulse
    { u with drop := fun i => if o i then ⟨q.stop i,q.pulse.test i⟩ else u.drop i }

def command (i : ι) (q : Entry ι) : Test :=
  ⟨q.pulse.marked i,q.pulse.test i,q.stop i⟩

def change (g : List ι) (c o : Field ι) (t : States ι) (p : Option (Entry ι)) :=
  next g (action c o p) t

def source (c : Field ι) (p : Option (Entry ι)) := Assignment.plain c (old p)

theorem offer : offers (action c o p) t = offers (Assignment.listen c o (old p)) t := by
  cases p <;> rfl

theorem echo (z : Roles g c o) (l : Linked g c o s t) :
    vote g (action c o p) t = vote g (source c p) s := by
  rw [source,←Assignment.echo (e:=old p) z l]
  cases p <;> rfl

theorem advance (z : Roles g c o) (l : Linked g c o s t) :
    Linked g c o (next g (source c p) s) (change g c o t p) := by
  have e := Assignment.advance (e:=old p) z l
  refine ⟨?_,e.cover⟩
  intro i m h
  rw [source,←e.original i m h]
  cases p
  · rfl
  · unfold change next
    simp [old,action,Assignment.listen,h,vote,offers]

theorem covered (z : Roles g c o) (l : Linked g c o s t) :
    (vote g (action c o (some q)) t).left = true := by
  rw [echo z l]
  obtain ⟨j,b,m,_⟩ := z.cover
  simp only [vote,List.any_eq_true,beq_iff_eq]
  refine ⟨j,b,?_⟩
  simp [offers,Duplex.state,source,old,Assignment.plain,Standings.digit,
    show s j = .live from l.cover j b m,off,m]

end Pinwheel.Collective.Checkpoint
