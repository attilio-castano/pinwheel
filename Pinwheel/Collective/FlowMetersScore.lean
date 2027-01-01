import Pinwheel.Collective.FlowMetersBound

/-! Record the same contacts with the masks of one of the meters. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j : Test ι α} {l : List (Test ι α)}
variable {k : α}

def asJob (k : α) (j : Test ι α) : Cover.Job ι := ⟨j.mask k,j.drop⟩
def asFrame (k : α) (j : Test ι α) (a : Pair) : Cover.Frame ι := (asJob k j,a)
def parts (k : α) (l : List (Test ι α)) (w : List Pair) := l.zipWith (asFrame k) w
def cold : States ι := fun _ => .live

theorem frame_shape (e : w.length = l.length) :
    (parts k l w).map Prod.fst = l.map (asJob k) := by
  induction l generalizing w <;> cases w <;>
    simp_all [parts,asFrame,List.zipWith]

theorem frame_alone (e : w.length = l.length) :
    Cover.Valid (parts k l w) ↔ alone w := by
  induction l generalizing w <;> cases w <;>
    simp_all [parts,Cover.valid_cons,asFrame,alone_cons,List.zipWith]
  simp [Cover.Valid,alone]

theorem frame_charge :
    Cover.score (parts k l w) = observe k l w := by
  induction l generalizing w <;> cases w <;>
    simp_all [parts,Cover.score,asFrame,asJob,observe,List.zipWith]

theorem frame_taps :
    Cover.taps i (parts k l w) = Cover.taps i (log l w) := by
  induction l generalizing w <;> cases w <;>
    simp_all [Cover.taps,parts,log,asFrame,asJob,row,List.zipWith]

theorem same_ready (h : Same g cold l w v) (e : i ∈ g) :
    Cover.spent (parts k l w) i = Cover.spent (parts k l v) i := by
  simp only [Cover.spent,Cover.finish,frame_taps]
  exact Cover.equivalent (h i e)

end Pinwheel.Collective.Flow.Counters
