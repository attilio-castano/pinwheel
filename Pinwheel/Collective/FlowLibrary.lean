import Pinwheel.Collective.FlowBeginScan
import Pinwheel.Collective.FlowAdapter
import Pinwheel.Collective.FlowChain

/-! Expose the common register and the helper. A calendar consumes
the helper. Ordinary register words leave it untouched. -/
namespace Pinwheel.Collective.Flow.Library

open Duplex hiding state
open Screen (Mask everybody nobody enroll seen)
open Silence (state group keep pick Date addSite)

variable {ι : Type} {g : List ι} {x y m f : Mask ι}
  {H : Mask ι → Mask ι} {t a b n j : Nat}
  {P : Choice.Rule ι} {l : List (Date ι)} {q : Listen.Test}
  {v : Mask ι → Bool}

def available (x : Mask ι) := state x .ready
def spent (x : Mask ι) := state x .early
def installed (_ : Unit) := forget (initial (ι:=Option ι))

abbrev Local (g : List ι) (h : Mask ι → Mask ι) (t : Nat) := Stage g enroll enroll h t
abbrev WithHelper (g : List ι) (h : Mask ι → Mask ι) (t : Nat) :=
  Stage (group g) available available h t

abbrev Field (ι : Type) := Bool × Mask ι

def veto (d : Field ι) :=
  issue false false ⟨fun i => i.isNone && d.1,addSite d.2 false⟩

def allow (d : Field ι) (x : Mask ι) := fun i => x i && !(d.1 && d.2 i)

def invited (ds : List (Field ι)) (x : Mask ι) := ds.foldl (fun y d => allow d y) x

theorem heard (d : Field ι) :
    any (group g) (available x) (fun i => i.isNone && d.1) = d.1 := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,group,available,state]

theorem action (d : Field ι) :
    Moves (group g) (available x) [veto d] (available (allow d x)) := by
  apply ordered_move (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩)
  funext i
  rw [finish_cons]
  change step (group g) (veto d) (available x) i = _
  rw [veto,change,heard]
  cases i
  · simp [effect,available,state,addSite]
  rename_i i
  simp only [available,state,allow,addSite,Option.elim_some,enroll,Screen.showAt,nobody]
  grind [effect,mark,free]

theorem layout : Route.covers (group g) id g := by
  intro i
  simp [group]

theorem port : Route.region id (enroll x) = available x := by
  funext i
  cases i <;> rfl

theorem init (a : Unit) : installed (ι:=ι) a = available everybody := by
  funext i
  cases i <;> rfl

theorem input : allow (true,Screen.opposite x) everybody = x := by
  funext i
  simp [allow,Screen.opposite,everybody]

theorem screening (ds : List (Field ι)) :
    Moves (group g) (available x) (ds.map veto) (available (invited ds x)) := by
  induction ds generalizing x
  · exact Moves.nil
  rename_i d ds ih
  exact (action d).trans ih

def screen (g : List ι) (ds : List (Field ι)) : WithHelper g (invited ds) ds.length :=
  ⟨ds.map veto,List.length_map _,fun _ => screening ds⟩

def load (g : List ι) (x : Mask ι) :
    Stage (group g) installed available (fun _ => x) 1 :=
  ⟨[veto (true,Screen.opposite x)],rfl,fun a => by
    have h := action (g:=g) (x:=everybody) (true,Screen.opposite x)
    rw [input,←init a] at h
    exact h⟩

def equip (u : Local g H t) : WithHelper g H t :=
  ⟨Route.script id u.code,Route.size.trans u.time,fun x => by
    have z := layout.moves (u.moves x)
    rwa [port,port] at z⟩

def policy (r : Choice.Plan P a b t) : Local P.jobs P.select t :=
  ⟨batch false false r.votes,(r.scheduled (x:=nobody)).1,fun _ => r.scheduled.2⟩

def grant (g : List ι) (f : Mask ι) (l : List (Date ι)) (x : Mask ι) :=
  keep x (pick g x f l)

def scan (g : List ι) (f : Mask ι) (l : List (Date ι)) :
    Stage (group g) available spent (grant g f l) (l.length+2) :=
  ⟨Silence.beginScan f l,Silence.slots,fun _ =>
    (Silence.gives (Nat.le_refl l.length)).moves⟩

def recover (c : Covers g) : Stage (group g) spent available id 3 :=
  ⟨Silence.reset ι,Silence.reset_length,fun _ => Silence.restart c⟩

def calendar (c : Covers g) (f : Mask ι) (l : List (Date ι)) :
    WithHelper g (grant g f l) (l.length+5) :=
  (scan g f l).thenDo (recover c)

theorem translated {u : Local g H t} (d : u.Sees j v q) :
    (equip u).Sees j v q := by
  intro z
  have r := layout.gives (d z)
  rw [port,port] at r
  exact r

theorem choice (e : j ≤ l.length) :
    (scan g f l).Sees (j+1) (fun x => j == Silence.index g x l) .early := by
  exact fun _ => Silence.gives e

theorem succeeds :
    (scan g f l).Sees (l.length+1) (fun x => !Silence.feasible g x l) .early := by
  intro z
  have k := choice (g:=g) (f:=f) (Nat.le_refl l.length) z
  simpa only [Silence.sentinel] using k

theorem result (c : Covers g) :
    (calendar c f l).Sees (l.length+1) (fun x => !Silence.feasible g x l) .early := by
  exact succeeds.left (recover c)

end Pinwheel.Collective.Flow.Library
