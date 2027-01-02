import Pinwheel.Collective.FlowLibrary

/-! Assemble the existing table example again and exchange the suffix
for the first available date. Both use the queue controller as the helper. -/
namespace Pinwheel.Collective.Flow.Library

open Duplex Screen Colors
open Admit (Request Graph)

variable {n : Nat} {a : Request} {b e : Graph}
  {f : SetOf n → SetOf n} {i : Fin n}
  {k : Mask (Fin n)} {l : List (Silence.Date (Fin n))}

def testBit (i : Fin n) : Local (List.finRange n) id 10 :=
  ⟨(Periodic.observe i []).map Binary.emit,by simp [Periodic.test_size],
    fun _ => (Periodic.test_vote (j:=i) (l:=[]) List.mem_finRange).moves⟩

def lookup (f : SetOf n → SetOf n) (i : Fin n) :=
  (Adapter.table f).thenDo (testBit i)

def repair (n : Nat) (a : Request) (b e : Graph) :
    Stage (Silence.group (List.finRange n)) installed available
      (fun _ => Chain.start n a b e) (2*n+1) :=
  ⟨Repair.code n a b e,Repair.sizes.2,fun _ => by
    simp only [←port]
    unfold Chain.start
    rw [Chain.input]
    exact Repair.moved⟩

def chain (a : Request) (b e : Graph) (f : SetOf n → SetOf n) (i : Fin n) :=
  (repair n a b e).thenDo (equip (lookup f i))

def appointment (a : Request) (b e : Graph) (k : Mask (Fin n)) (l : List (Silence.Date (Fin n))) :=
  (repair n a b e).thenDo (scan (List.finRange n) k l)

theorem testResult : (testBit i).Sees 4 (fun x => !x i) .late := by
  intro x
  simpa [testBit] using
    (Periodic.test_vote (x:=x) (j:=i) (l:=[]) List.mem_finRange)

theorem lookupResult :
    (lookup f i).Sees (Chain.question n) (fun x => !f x i) .late := by
  exact testResult.right (Adapter.table f)

theorem sameCode :
    (chain a b e f i).code = Chain.program a b e f i := by
  simp only [chain,repair,Chain.program,equip,lookup,Adapter.table,testBit,Stage.thenDo,Chain.stage,
    Adapter.same,List.map_append]

theorem chainResult :
    (chain a b e f i).Sees (Chain.atSlot n) (fun _ => !f (Chain.start n a b e) i) .late := by
  exact (translated lookupResult).right (repair n a b e)

theorem calendarResult :
    (appointment a b e k l).Sees (2*n+1+(l.length+1))
      (fun _ => !Silence.feasible (List.finRange n) (Chain.start n a b e) l) .early := by
  exact succeeds.right (repair n a b e)

end Pinwheel.Collective.Flow.Library
