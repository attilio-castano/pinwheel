import Pinwheel.Collective.AssignmentPreserve

/-! A listener loses at the first B, then wakes at retirement regardless of A. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}

def Late (t : States ι) (i : ι) := t i = .b6 ∨ t i = .b7

def marks (ps : List (Pulse ι)) (i : ι) := ps.map fun p => p.marked i

def after (g : Group ι) (c o : Field ι) (t : States ι) (q : Pulse ι) :=
  next g (tap c o q) t

def hears (g : Group ι) (c o : Field ι) (t : States ι) (q : Pulse ι) :=
  (vote g (tap c o q) t).right

def filtered (ps : List (Pulse ι)) (i : ι) (bs : List Bool) :=
  bs.zipWith (fun b q => b && q.test i) ps

def direct (ps : List (Pulse ι)) (i : ι) := ∀ q ∈ ps, q.test i = true

theorem stays (l : Late t i) : Late (after g c o t q) i := by
  rcases l with e|e <;> simp [after,Late,next,Duplex.update,e,tap,full] <;> grind

theorem lateOff (l : Late t i) : off (t i) = true := by
  rcases l with e|e <;> rw [e] <;> rfl

theorem nextListen (hi : Member g o i) (l : Live t i) :
    after g c o t q i = if hears g c o t q && q.test i then .b6 else .live := by
  unfold Live at l
  simp [after,hears,next,l,tap,hi.2,Duplex.update]

theorem charge (hi : Member g o i) (l : Live t i) :
    (offers (tap c o q) t i != .silent).toNat = (q.marked i).toNat := by
  unfold Live at l
  cases h : q.marked i <;> simp [offers,Duplex.state,off,l,tap,hi.2,h] <;> rfl

theorem release (no : c i = false) (l : Live t i ∨ Late t i) :
    Live (next g (retire c) t) i := by
  unfold Live Late at l
  unfold Live next
  have b := Standings.finalB (c:=c) (g:=g) (s:=t)
  rcases l with e|e|e <;> simp only [Duplex.update,e,b] <;> simp [retire,no]

theorem quiet (no : c i = false) : offers (retire c) t i = .silent := by
  simp [offers,Duplex.state,retire,no]

theorem first : word g c o t (q::ps) =
    hears g c o t q :: word g c o (after g c o t q) ps := by
  rfl

theorem scanR : (scan g c o t (q::ps)).relayHits i =
    (offers (tap c o q) t i != .silent).toNat + (scan g c o (after g c o t q) ps).relayHits i := by
  rfl

theorem scanD : (scan g c o t (q::ps)).detectorHits i =
    (off (after g c o t q i)).toNat + (scan g c o (after g c o t q) ps).detectorHits i := by
  rfl

theorem late (l : Late t i) :
    Late (scan g c o t ps).finish i ∧ (scan g c o t ps).relayHits i = 0 ∧
    (scan g c o t ps).detectorHits i = ps.length := by
  induction ps generalizing t
  · exact ⟨l,rfl,rfl⟩
  rename_i q ps ih
  have a := stays (g:=g) (c:=c) (o:=o) (q:=q) l
  obtain ⟨b,r,d⟩ := ih a
  refine ⟨b,?_,?_⟩
  · rw [scanR,r]
    simp [offers,Duplex.state,lateOff l]
  · rw [scanD,d,lateOff a]
    simp [Nat.add_comm]

end Pinwheel.Collective.Assignment
