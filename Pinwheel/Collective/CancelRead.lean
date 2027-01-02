import Pinwheel.Collective.CancelPairs

/-! Load the private attendance, then expose the answers as wire values, detector dates and a table lookup. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable [DecidableEq ι]

def load (xs : List ι) : Action ι :=
  ⟨fun _ => .left,fun i => ⟨decide (i ∉ xs),false⟩,full⟩

def hello : Pair := ⟨true,false⟩

def date (w : List (Action ι)) (xs : List ι) (i : ι) :=
  if i ∈ xs then linger w xs i+1 else 0

theorem began (pos : g ≠ []) (xs : List ι) : vote g (load xs) Duplex.initial = hello := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil g pos
  simp [vote,Duplex.offers,Duplex.state,Duplex.initial,Duplex.off,load,hello]
  exact ⟨i,hi⟩

theorem opened (pos : g ≠ []) (sub : xs ⊆ g) :
    present g (next g (load xs) Duplex.initial) xs := by
  intro i
  rw [free,next,began pos]
  simp [Duplex.initial,Duplex.update,hello,Duplex.off,load]
  grind

theorem validDate (i : ι) :
    date w xs i = w.length+1 ↔ i ∈ run w xs := by
  unfold date
  split
  · rename_i h
    simpa using (sentinel (w:=w) h)
  rename_i h
  simp [show i ∉ run w xs from fun a => h (inside w xs a)]

theorem credit (pos : g ≠ []) (sub : xs ⊆ g) (h : held w) (key : i ∈ g) :
    date w xs i + (play g Duplex.initial (load xs::w)).detectorHits i = w.length+1 := by
  have p := opened pos sub
  have c := balance p h key
  have e : i ∈ xs ↔ Duplex.off (next g (load xs) Duplex.initial i) = false := by
    simp [p i,free,key]
  simp only [date,play,Duplex.payD,e]
  cases d : Duplex.off (next g (load xs) Duplex.initial i)
  · simp only [↓reduceIte,Bool.toNat_false]
    omega
  have z := gone (show i ∉ xs by simp [e,d]) w
  simp only [Bool.true_eq_false,↓reduceIte,Bool.toNat_true]
  omega

theorem signal (pos : g ≠ []) (sub : xs ⊆ g) (h : held w) :
    (play g Duplex.initial (load xs::w)).words = hello :: log w xs := by
  simp only [play,began pos,words h (opened pos sub)]

theorem measure (pos : g ≠ []) (sub : xs ⊆ g) (h : held w) (t : Nat) :
    total (fun _ => full) t (play g Duplex.initial (load xs::w)).words = pairs w xs := by
  rw [paid,signal pos sub h,List.countP_cons]
  rfl

end Pinwheel.Collective.Cancel
