import Pinwheel.Collective.CoincidenceReserve

/-! Drive once at the start or remain silent throughout. Keep both other outputs. -/
namespace Pinwheel.Collective.Checkpoint

variable {v : Test} {vs : List Test} {bs cs : List Bool} {a b : Bool}
  {ns : List Nat} {ts : List (List Test)} {d n : Nat}

def init (b : Bool) : List Test → List Test
  | [] => []
  | v::vs => { v with drive := b } :: vs.map (fun x => { x with drive := false })

theorem initLength : (init b vs).length = vs.length := by
  cases vs <;> simp [init]

theorem initCons : init b (v::vs) = { v with drive := b } :: init false vs := by
  cases vs <;> rfl

theorem marked : row (init b vs) bs =
    {row vs bs with paid := if vs.isEmpty then 0 else b.toNat} := by
  induction vs generalizing bs b
  · rfl
  rename_i v vs ih
  rw [initCons,row,row,ih]
  simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
  split
  · rfl
  split
  · rfl
  simp [enter]

end Pinwheel.Collective.Checkpoint
