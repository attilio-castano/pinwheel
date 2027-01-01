import Pinwheel.Collective.ListenInvoice

/-! Assemble private tests and drives independently at each port. No new control slots. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered Roles Linked run replay round marks)
open Standings (Field Member Live Column enter)
open Duplex (States play initial off offers)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i : ι} {f : ι → Nat}
  {ps : List (Pulse ι)} {rs : List (List (Pulse ι))} {bs ms cs : List Bool} {d k n m : Nat}
  {xs : List (Field ι)} {zs : List Nat}

structure Query where
  test : List Bool
  drive : List Bool
  deriving Repr, DecidableEq

def Fits (d : Nat) (q : Query) := q.test.length = d ∧ q.drive.length = d

def build (us : List (Column ι)) (q : ι → Query) : List (Pulse ι) :=
  List.ofFn fun j : Fin us.length =>
    ⟨us[j], fun i => (q i).drive[j.val]?.getD false, fun i => (q i).test[j.val]?.getD false⟩

def series (xs : List (Field ι)) (qs : List (ι → Query)) :=
  qs.map (build (Standings.mark Standings.always xs))

variable {us : List (Column ι)} {q : ι → Query} {qs : List (ι → Query)}

theorem buildSize : (build us q).length = us.length := by
  simp [build]

theorem keys : Assignment.asks (build us q) = us := by
  simp [Assignment.asks,build,List.map_ofFn,Function.comp_def]

theorem testLine (e : Fits us.length (q i)) : checks (build us q) i = (q i).test := by
  apply List.ext_getElem (by simp [checks,buildSize,e.1])
  intro j a b
  simp [checks,build,List.getElem?_eq_getElem b]

theorem driveLine (e : Fits us.length (q i)) : marks (build us q) i = (q i).drive := by
  apply List.ext_getElem (by simp [marks,buildSize,e.2])
  intro j a b
  simp [marks,build,List.getElem?_eq_getElem b]

theorem programmed (e : Fits us.length (q i)) :
    bill (build us q) i n = quoteFor (encode us.length n) (q i).test (q i).drive := by
  rw [bill,buildSize,testLine e,driveLine e]

theorem literalAt (e : Fits us.length (q i)) (w : encode us.length n = bits xs j) :
    bill (build us q) i n =
      ⟨hits xs (q i).test (q i).drive j,whenAt xs (q i).test j⟩ := by
  rw [programmed e,w,oneLabel]

theorem shape : Assignment.slots (series xs qs) = Standings.dense xs qs.length := by
  induction qs
  · rfl
  rename_i q qs ih
  change Assignment.asks (build _ q) :: Assignment.slots (series xs qs) = _
  rw [keys,ih,List.length_cons]
  simp [Standings.dense,Standings.ask,List.replicate_succ]

theorem valid : Standings.Aligned xs.length (Standings.label xs) (Assignment.slots (series xs qs)) := by
  rw [shape]
  intro p h
  simp [Standings.dense,Standings.ask] at h
  rw [h.2]
  exact Standings.valid

end Pinwheel.Collective.Listen
