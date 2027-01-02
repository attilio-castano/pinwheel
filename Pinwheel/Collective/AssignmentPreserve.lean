import Pinwheel.Collective.AssignmentContact

/-! Arbitrary listener masks preserve every public vote and both balances of every original participant. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}

def base (g : Group ι) (c : Field ι) (s : States ι) (es : List (Event ι)) :=
  play g s (es.map (plain c))

def run (g : Group ι) (c o : Field ι) (t : States ι) (es : List (Event ι)) :=
  play g t (es.map (listen c o))

structure Same (g : Group ι) (c o : Field ι) (s t : States ι) (es : List (Event ι)) : Prop where
  next : Linked g c o (base g c s es).finish (run g c o t es).finish
  words : (run g c o t es).words = (base g c s es).words
  r : ∀ i ∈ g, o i = false → (run g c o t es).relayHits i = (base g c s es).relayHits i
  d : ∀ i ∈ g, o i = false → (run g c o t es).detectorHits i = (base g c s es).detectorHits i

def round (ps : List (Pulse ι)) := ps.map Event.compare ++ [.leave]

def scan (g : Group ι) (c o : Field ι) (t : States ι) (ps : List (Pulse ι)) :=
  run g c o t (ps.map Event.compare)

def asks (ps : List (Pulse ι)) := ps.map Pulse.key

def word (g : Group ι) (c o : Field ι) (t : States ι) (ps : List (Pulse ι)) :=
  (scan g c o t ps).words.map Pair.right

variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}

theorem mirror (z : Roles g c o) (l : Linked g c o s t) :
    Same g c o s t es := by
  induction es generalizing s t
  · exact ⟨l,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  rename_i e es ih
  have a := advance (e:=e) z l
  have f := ih a
  have b := congr (congrArg List.cons (echo (e:=e) z l)) f.words
  refine ⟨f.next,b,?_,?_⟩
  · intro i m n
    have h := congr (congrArg Nat.add (congrArg (fun r => (r != Offer.silent).toNat)
    (localOffer (e:=e) l m n))) (f.r i m n)
    exact h
  · intro i m n
    have h := congr (congrArg Nat.add (congrArg (fun r => (off r).toNat)
    (a.original i m n))) (f.d i m n)
    exact h

theorem project : ((ps.map Event.compare).map (plain c)) = Standings.scan c (asks ps) := by
  simp [Standings.scan,asks,Function.comp_def,plain]

theorem roundBase : base g c s (round ps) = play g s (Standings.roundSlots c (asks ps)) := by
  rw [base,round,List.map_append,project]
  rfl

theorem rightWord (z : Roles g c o) (l : Linked g c o s t) :
    word g c o t ps = Standings.answers g c s (asks ps) := by
  rw [word,scan,(mirror z l).words,base,project]
  rfl

theorem returnTo (z : Roles g c o) (l : Linked g c o s t) :
    Linked g c o (Standings.out g c s (asks ps)) (run g c o t (round ps)).finish := by
  have f := (mirror (es:=round ps) z l).next
  rw [roundBase,Standings.playRound.1] at f
  exact f

end Pinwheel.Collective.Assignment
