import Pinwheel.Collective.FlowProgram

/-! The composition boundary only requires agreement for all incoming
phases representing a pool. Inside a macro, contacts outside the ordered fragment
are permitted. Retain the exact public answers and both bills. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s : Pool ι} {p : States ι} {r v : Report ι}
  {w u : List (Action ι)} {i : ι}

def Realizes (g : List ι) (s : Pool ι) (w : List (Action ι)) (r : Report ι) :=
  ∀ p : States ι, forget p = s → report (play g p w) = r

def encode (s : Pool ι) : States ι := fun i =>
  match s i with
  | .ready => .live
  | .early => .a4
  | .late => .b6

theorem decode_encode : forget (encode s) = s := by
  funext i
  unfold forget encode
  cases s i <;> rfl

theorem ordered_macro (ok : Valid w) : Realizes g s w (run g s w) := by
  rintro p rfl
  exact (refine ok).symm

theorem join_report (x y : Summary ι) : report (chain x y) = append (report x) (report y) := by
  rfl

theorem Realizes.thenDo (a : Realizes g s w r) (b : Realizes g r.finish u v) :
    Realizes g s (w ++ u) (append r v) := by
  intro p e
  have x := a p e
  have q := b (play g p w).finish (congrArg Report.finish x)
  rw [concat,join_report,x,q]

theorem Realizes.limit (a : Realizes g s w r) : r.offers i ≤ w.length ∧ r.holds i ≤ w.length := by
  rw [←a _ decode_encode]
  exact Duplex.price g _ w i

end Pinwheel.Collective.Flow
