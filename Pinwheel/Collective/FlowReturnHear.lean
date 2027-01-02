import Pinwheel.Collective.FlowReturnWidth

/-! A reply used in composition can also distinguish tables that return the same bit. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex Line

variable {ext : Nat → Nat → Bool} {P : Nat → Prop} {n j : Nat}

theorem Offers.sample (o : Offers ext n P) (h : Least P j) (i : Nat) :
    ext i 6 = (i == j) := by
  obtain ⟨k,_,pick,send⟩ := o
  rw [←pick.unique h]
  have s := send Duplex.empty Duplex.full i 6 (fun _ => ⟨rfl,rfl⟩) (by decide)
  simpa [gate,marker,addB,Duplex.empty,Duplex.full] using s

namespace Edit
open Observe Program.StreamingReady Pipeline

def pulse (r : Fin 8) (i : Fin 4) := i.val == Search.crew r.val
def listen (r : Fin 8) (_ : Unit) := (pulse r 0, readRow r 2)
def hear (q : Fin 16) (r : Fin 8) (_ : Unit) := (pulse r, readRow r q)

variable {x : Roster} {u : Input} {a : Fin 16} {b d : Nat}
  {p : Program} {h : Execution d p}

theorem heard (o : Offers (overlay h 810 1) 4
    (ask (vacant u.1 u.2) Six.crews ((directoryRows x).map Six.names))) (i : Fin 4) :
    (h.state (817+12*i.val)).pins.enabled[0] = pulse (x (address u)) i := by
  have l : (directoryRows x).length = 7 := List.length_ofFn
  have z := o.sample (forwards (a:=u.1) (b:=u.2) l).2 i.val
  rw [assignment_at x u] at z
  rw [overlay,show 810+2+(12*i.val+6)-1 = 817+12*i.val by omega] at z
  exact z

def oneTap : Classes listen 3 := by
  refine ⟨group,fun j => represent (j.castLE (by decide)),by decide +kernel,?_⟩
  simp only [listen,forall_const]
  decide +kernel

def allTaps (q : Fin 16) : Classes (hear q) 4 := by
  refine ⟨who,represent,by decide +kernel,?_⟩
  intro i j
  simp only [hear,Prod.mk.injEq,forall_const,Fin.ext_iff,who]
  constructor
  · intro e
    simp [funext_iff,pulse,readRow,e]
  rintro ⟨h,_⟩
  have e := congrFun h (who i)
  simpa [pulse,who] using e

theorem onePrice : Nonempty (Summary address listen b) ↔ 12 ≤ b := by
  rw [capacity oneTap (by decide) reach,←capacity three (by decide) reach]
  exact twoQuestions

theorem fourPrice : Nonempty (Summary address (hear a) b) ↔ 14 ≤ b := by
  rw [capacity (allTaps a) (by decide) reach,←capacity allFour (by decide) reach]
  exact anyQuestion

def normal : Roster := fun i => (#[3,0,6,7,4,2,0] : Array (Fin 8))[i.val]'i.isLt
def extra : Roster := fun i => if i = 4 then 5 else normal i

/-- Changing row 4 from 4 to 5 is invisible to the fixed question for all requests. -/
theorem invisible (i : Input) :
    answer i.1 i.2 (directoryRows normal) 2 = answer i.1 i.2 (directoryRows extra) 2 := by
  exact (sufficient (a:=2) (x:=normal) (y:=extra)).mpr (by decide +kernel) i

theorem expose :
    let i := address (53,62)
    pulse (normal i) 0 = false ∧ pulse (extra i) 0 = true ∧
    dates (normal i) 2 = (836,false) ∧ dates (extra i) 2 = (812,false) ∧
    readRow (normal i) 1 ≠ readRow (extra i) 1 := by
  decide +kernel

end Edit

end Pinwheel.Collective.Flow.Return
