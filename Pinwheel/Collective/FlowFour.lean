import Pinwheel.Collective.FlowCoreTable

/-! One mask, on late slots only. The other two commands are global.
The state is L ⊆ X, the late holds among people not held early. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

inductive Cmd (ι : Type) where
  | question (v : Mask ι)
  | protect (v : Mask ι)
  | wake
  | retire

def lower : Cmd ι → Core.Op ι
  | .question a => Core.query a
  | .protect a => Core.B true a (opposite a)
  | .wake => Core.breathe ι
  | .retire => Core.A true everybody everybody

def run (g : List ι) (s : Pool ι) (w : List (Cmd ι)) := Core.run g s (w.map lower)
def tape (w : List (Cmd ι)) := (w.map lower).map Core.Op.emit

variable {w v : List (Cmd ι)} {p : Cmd ι}

def commit (ι : Type) : List (Cmd ι) := [.retire,.question nobody]
def send (y : Mask ι) := [.protect (opposite y)] ++ commit ι

theorem thenDo : run g s (v++w) = run g (run g s v) w := by
  rw [run,List.map_append,Core.thenDo]; rfl

theorem one : run g s [p] = step g (lower p).emit s := by
  rfl

theorem moves (h : run g s w = enroll y) : Moves g s (tape w) (enroll y) := by
  exact Core.moves h

theorem cost : (tape w).length = w.length := by
  simp [tape]

theorem clear : run g s [.question nobody] = step g (rest flush) s := by
  rw [one]
  funext i
  rw [step_flush,step]
  have z : answers g (lower (.question nobody)).emit s = empty := by
    simp [answers,lower,Core.query,Core.B,Core.Op.emit,issue,Flow.send,nobody,empty]
  rw [z]
  cases s i <;> rfl

theorem commits : run g s (commit ι) = Core.run g s (Core.close everybody) := by
  rw [show commit ι = [.retire] ++ [.question nobody] by rfl,thenDo,clear]
  rfl

theorem sends : run g s (send y) = Core.run g s (Core.divert y) := by
  rw [send,thenDo,commits,one,Core.divert,Core.thenDo,Core.one]
  simp [lower,double,Core.testOp,Core.cover]

end Pinwheel.Collective.Flow.Four
