import Pinwheel.Collective.FlowBinaryTable

/-! A fixed five-slot clock. At the internal cut one beat tests a
register bit and uses the flag to choose between two masked updates.
A missing index is an unconditional write with flag set. -/
namespace Pinwheel.Collective.Flow.Periodic

open Duplex Screen Binary

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  [DecidableEq ι] {l : List ι}

structure Write (ι : Type) where
  retain : Mask ι := everybody
  add : Mask ι := nobody

def Write.apply (w : Write ι) (x : Mask ι) := plus (cut x w.retain) w.add

structure Instr (ι : Type) where
  atSite : Option ι
  yes : Write ι := {}
  no : Write ι := {}

abbrev State (ι : Type) := Mask ι × Bool

def save (p : State ι) := pack p.1 p.2

def select (x : Mask ι) (b : Bool) (u : Instr ι) :=
  !b || u.atSite.all x

def change (s : State ι) (u : Instr ι) : State ι :=
  let q := select s.1 s.2 u
  ⟨(if q then u.yes else u.no).apply s.1,q⟩

def Instr.lower (u : Instr ι) :=
  let test := fun i => some i == u.atSite
  [A test,A u.yes.retain,B (cut (opposite test) u.no.retain),B u.yes.add,B u.no.add]

variable {u : Instr ι} {a d : Write ι}

theorem affirm (c : Covers g) (e : select x b u = true) :
    Does g (pack x b) u.lower (pack (u.yes.apply x) true) := by
  let test := fun i => some i == u.atSite
  have v : b = false ∨ seen g (opposite x) test = false := by
    cases h : u.atSite <;> simp [select,h,test,←Bool.not_eq_true,seen_iff,opposite] at e ⊢ <;> grind
  let k := cut (opposite test) u.no.retain
  have t := ((Binary.release c v).thenDo (Binary.enter (m:=u.yes.retain) c)).thenDo (open_all (m:=k) c)
  exact (t.thenDo (union_B (m:=u.yes.add) c)).thenDo (open_all (m:=u.no.add) c)

theorem deny (c : Covers g) (e : select x b u = false) :
    Does g (pack x b) u.lower (pack (u.no.apply x) false) := by
  cases h : u.atSite
  · simp [select,h] at e
  rename_i i
  obtain ⟨rfl,k⟩ : b = true ∧ x i = false := by simpa [select,h] using e
  let t := cut (opposite (solo i)) u.no.retain
  have r := reject_at u.yes.retain (m:=t) c k (by simp [t,Binary.cut,opposite,solo])
  have q : Binary.cut x t = Binary.cut x u.no.retain := by
    funext j
    simp [Binary.cut,t,opposite,solo]
    grind
  have f : (fun j => some j == u.atSite) = solo i := by funext j; simp [h,solo]
  rw [Instr.lower,f]
  rw [q] at r
  exact (r.thenDo (open_all (m:=u.yes.add) c)).thenDo (union_B (m:=u.no.add) c)

theorem implements (c : Covers g) {s : State ι} : Does g (save s) u.lower (save (change s u)) := by
  rcases s with ⟨x,b⟩
  cases h : select x b u
  · simpa [change,save,h] using deny c h
  simpa [change,save,h] using affirm c h

def run (s : State ι) (us : List (Instr ι)) := us.foldl change s

def beginWith (m : Mask ι) := [A m,B nobody,B nobody,B nobody]

def code (x : Mask ι) (us : List (Instr ι)) :=
  beginWith x ++ us.flatMap Instr.lower ++ [A nobody]

def result (x : Mask ι) (us : List (Instr ι)) := (run (x,true) us).1

variable {us vs : List (Instr ι)} {s : State ι}

theorem block (c : Covers g) :
    Does g (save s) (us.flatMap Instr.lower) (save (run s us)) := by
  rw [Does,List.map_flatMap]
  exact Moves.fold (g:=g) (l:=us) (x:=s) (embed:=save) (step:=change)
    (compile:=fun u : Instr ι => u.lower.map Binary.emit) (fun u _ a => implements (u:=u) (s:=a) c)

omit [DecidableEq ι] in
theorem launch (c : Covers g) :
    Does g (enroll y) (beginWith m) (save (Binary.cut y m,true)) := by
  exact (((Binary.enter c).thenDo (open_all c)).thenDo (invert c)).thenDo (open_all c)

theorem perform (c : Covers g) :
    Does g (enroll y) (code m us) (enroll (result (Binary.cut y m) us)) := by
  exact ((launch c).thenDo (block c)).thenDo (close c)

theorem compile (c : Covers g) :
    Does g (enroll x) (code everybody us) (enroll (result x us)) := by
  have e : Binary.cut x everybody = x := by funext i; simp [Binary.cut,everybody]
  simpa only [e] using perform (y:=x) (m:=everybody) (us:=us) c

theorem load (c : Covers g) :
    Does g (forget initial) (code x us) (enroll (result x us)) := by
  have e : Binary.cut everybody x = x := by funext i; simp [Binary.cut,everybody]
  simpa only [e] using! perform (y:=everybody) (m:=x) (us:=us) c

def rhythm (k : Nat) := (List.replicate k [false,true,true,true,false]).flatten

theorem markers : (code m us).map Prod.fst = rhythm (us.length+1) := by
  induction us
  · rfl
  rename_i i l ih
  rw [List.length_cons,show rhythm (l.length+1+1) = [false,true,true,true,false] ++ rhythm (l.length+1) by
    rw [rhythm,List.replicate_succ,List.flatten_cons]; rfl,←ih]
  simp [code,Instr.lower,beginWith,A,B]

theorem duration : (code m us).length = 5*(us.length+1) := by
  have h := congrArg List.length (markers (m:=m) (us:=us))
  simpa [rhythm,List.length_flatten,List.map_replicate,List.sum_replicate_nat,Nat.mul_comm] using h

end Pinwheel.Collective.Flow.Periodic
