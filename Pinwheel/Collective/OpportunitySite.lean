import Pinwheel.Collective.OpportunityProgram

/-! Projection to one private port. The compiler receives a width for a waiting
port, its local bits for a bidder, or its own search mask for a listener. -/
namespace Pinwheel.Collective.Opportunity

open Duplex (Action Pair Offer full empty)
open Standings (Field)
open Checkpoint (Entry Test)

variable {ι : Type} {g : List ι} {a h : Field ι} {i : ι} {v : Round ι}
  {vs : List (Round ι)} {q : Entry ι} {ps : List (Entry ι)}
  {us : List (Field ι)} {k : Nat}

structure Stroke where
  give : Offer
  drop : Pair
  keep : Pair
  deriving DecidableEq, Repr

def hear (z : Test) : Stroke :=
  ⟨if z.drive then .left else .silent,⟨z.stop,z.test⟩,full⟩

def send (mark b : Bool) : Stroke :=
  ⟨if b then .right else if mark then .silent else .left,⟨false,!b⟩,full⟩

def compare (mark : Bool) : List Bool → List Stroke
  | [] => []
  | b::bs => send mark b :: compare (mark && b) bs

def depart : Stroke := ⟨.left,⟨true,false⟩,⟨true,false⟩⟩

def rest : Stroke := ⟨.silent,empty,⟨true,false⟩⟩

def first (active : Bool) : Stroke := ⟨.left,⟨!active,false⟩,full⟩

inductive Job
  | compete (bs : List Bool)
  | require (bs : List Bool)
  | wait (d : Nat)
  deriving DecidableEq, Repr

def compile : Job → List Stroke
  | .compete bs => compare true bs ++ [depart]
  | .require cs => (gate false cs).map hear ++ [rest]
  | .wait d => (wait d).map hear ++ [rest]

def own (i : ι) (v : Round ι) : Job :=
  match v.role i with
  | .bid => .compete (v.bits.map (fun b => b i))
  | .check cs => .require cs
  | .idle => .wait v.bits.length

def atSite (i : ι) (u : Action ι) : Stroke := ⟨u.offer i,u.drop i,u.keep⟩

def keyAt (i : ι) (c : Standings.Column ι) := send (c.mark i) (c.high i)

theorem at_bidder (m : bids v i = true) :
    atSite i (Checkpoint.action (bids v) (monitors h v) (some q)) = keyAt i q.pulse.key := by
  simp [atSite,Checkpoint.action,Assignment.tap,monitors,m,Standings.digit,keyAt,send]

theorem at_listener (m : monitors h v i = true) :
    atSite i (Checkpoint.action (bids v) (monitors h v) (some q)) =
      hear (Checkpoint.command i q) := by
  simp [atSite,Checkpoint.action,Assignment.tap,m,Checkpoint.command,hear]
  rfl

theorem at_cover (m : bids v i = false) (y : h i = true) :
    atSite i (Checkpoint.action (bids v) (monitors h v) (some q)) =
      hear ⟨true,false,false⟩ := by
  simp [atSite,Checkpoint.action,Assignment.tap,monitors,m,y,Standings.digit,hear]

theorem mark_eq :
    (Standings.mark h us).map (keyAt i) = compare (h i) (us.map fun p => p i) := by
  induction us generalizing h
  · rfl
  rename_i b us ih
  rw [Standings.mark,List.map_cons,List.map_cons,compare,ih]
  rfl

theorem arrange :
    (actions h v).map (atSite i) =
      (entries v).map (fun q => atSite i (Checkpoint.action (bids v) (monitors h v) (some q))) ++
      [if bids v i then depart else rest] := by
  simp only [actions,Checkpoint.round,List.map_append,List.map_map,List.map_cons,
    List.map_nil,Function.comp_def]
  cases y : bids v i <;>
    simp [atSite,Checkpoint.action,Standings.retire,y,depart,rest,empty]

theorem bidder (y : v.role i = .bid) :
    (actions h v).map (atSite i) = compile (own i v) := by
  have b : bids v i = true := by simp [bids,y]
  rw [arrange,own,y]
  simp only [at_bidder b,b,if_true,compile]
  have e := congrArg (List.map (keyAt i)) (columns (v:=v))
  rw [Checkpoint.keys,List.map_map,mark_eq] at e
  exact congrArg (fun l => l ++ [depart]) e

theorem listener (z : Legal g h v) (m : i ∈ g) (y : h i = false) (b : bids v i = false) :
    (actions h v).map (atSite i) = compile (own i v) := by
  have k : monitors h v i = true := by simp [monitors,y,b]
  rw [arrange]
  simp only [at_listener k,b,Bool.false_eq_true,if_false]
  have e := congrArg (List.map hear) (z.compile m)
  rw [List.map_map] at e
  simp only [Function.comp_def] at e
  rw [own,e,tests]
  cases q : v.role i
  · simp [bids,q] at b
  · rfl
  rfl

theorem covering (z : Legal g h v) (m : i ∈ g) (y : h i = true) :
    (actions h v).map (atSite i) = compile (own i v) := by
  have b : bids v i = false := by simp [bids,z.reserved _ m y]
  rw [arrange,own,z.reserved _ m y]
  simp only [at_cover b y,b,Bool.false_eq_true,if_false,compile,wait]
  simp [List.map_const',entry_length]

theorem local_job (z : Legal g h v) (m : i ∈ g) :
    (actions h v).map (atSite i) = compile (own i v) := by
  cases y : h i
  · cases c : bids v i
    · exact listener z m y c
    · exact bidder (by simpa [bids] using c)
  exact covering z m y

theorem independent (z : Valid g h vs) (m : i ∈ g) :
    (tape h a vs).map (atSite i) = first (a i) :: (vs.map (own i)).flatMap compile := by
  induction vs
  · simp [tape,body,first,atSite,Standings.load,Standings.always]
  rename_i v vs ih
  have u := ih z.cons.2
  simp only [tape,List.map_cons,List.cons.injEq] at u
  rw [tape,body,List.flatMap_cons,List.map_cons,List.map_append,local_job z.cons.1 m,
    ←body,u.1,u.2,List.map_cons,List.flatMap_cons]

end Pinwheel.Collective.Opportunity
