import Pinwheel.Collective.StarsCapacity
import Pinwheel.Collective.DispatchAdmission

/-! Supply the private words to the dispatch compiler. Each row has a fixed
set of tests and a different possible word for every requested vehicle. -/
namespace Pinwheel.Collective.Stars

variable {n u a d : Nat} {w : List Nat} {x y : Name} {l : Family}
  {v i j : Fin n} {value : Int → Nat}
  {r : Row n} {rs : List (Row n)} {f : Fin n → Name}

def gate (r : Row n) (j : Fin n) : Dispatch.Gate n :=
  ⟨r.send j, r.test, fun i cs e => (r.fit j).trans (r.size i cs e)⟩

def calls (rs : List (Row n)) (j : Fin n) := rs.map (fun r => gate r j)

theorem admit_gate : (gate r j).admit i = passes (r.test i) (r.send j) := by
  rfl

theorem admit_iff {p : Dispatch.Pool n} :
    Dispatch.admit p (calls rs j) i = true ↔ p i = true ∧ heard rs i j := by
  simp [Dispatch.admit,calls,List.all_eq_true,admit_gate,heard]

theorem exactly : Isolates rs ↔
    ∀ j, Dispatch.admit (fun _ => true) (calls rs j) = Dispatch.sole j := by
  constructor
  · intro h j
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [admit_iff,h i j,Dispatch.sole]
  intro h i j
  have e := congrFun (h j) i
  simpa [admit_iff,Dispatch.sole] using Bool.eq_iff_iff.mp e

theorem price_call : Dispatch.overheadOf (calls rs j) = cost (widths rs) := by
  simp [Dispatch.overheadOf,calls,cost,widths,gate,Row.fit,Function.comp_def]

end Pinwheel.Collective.Stars
