import Pinwheel.Collective.FlowExact

/-! One broadcast. Both its timing and the rule for missing answers can
be chosen. The other hold renews unconditionally. No fillers. -/
namespace Pinwheel.Collective.Flow.Core

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι}
  {s : Pool ι} {x y a d : Mask ι} {b r : Bool}

structure Op (ι : Type) where
  late : Bool
  keep : Bool
  speakers : Mask ι
  listeners : Mask ι

def Op.emit (u : Op ι) : Action ι :=
  { issue u.late false ⟨u.speakers,u.listeners⟩ with
    keep := if u.late then ⟨true,u.keep⟩ else ⟨u.keep,true⟩ }

def run (g : List ι) (s : Pool ι) (w : List (Op ι)) := finish g s (w.map Op.emit)

def A (r : Bool) (a d : Mask ι) : Op ι := ⟨false,r,a,d⟩
def B (r : Bool) (a d : Mask ι) : Op ι := ⟨true,r,a,d⟩
def testOp (t : Test ι) := B t.renew t.fromSet t.target

def close (d : Mask ι) := [A true everybody d,B false nobody nobody]
def invert (ι : Type) := B (ι:=ι) false everybody everybody

variable {w v : List (Op ι)} {q : Op ι} {u : Test ι} {ts : List (Test ι)}

theorem valid : Valid (w.map Op.emit) := by
  intro u m
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  by_cases e : q.late = true
  · exact .inl (by simp [Op.emit,e])
  right
  simp [Op.emit,issue,e]
  grind

theorem cost : (w.map Op.emit).length = w.length := by
  simp

theorem moves (e : run g s w = enroll y) : Moves g s (w.map Op.emit) (enroll y) := by
  exact ordered_move valid e

theorem thenDo : run g s (v++w) = run g (run g s v) w := by
  rw [run,List.map_append,finish_append]; rfl

theorem one : run g s [q] = step g q.emit s := by
  rfl

theorem reportB : (answers g (testOp u).emit s).right = (answers g u.slot s).right := by
  unfold answers
  dsimp only
  congr 1
  funext i
  simp only [send,testOp,B,Op.emit,issue,Test.slot]
  grind

theorem same : step g (testOp u).emit s = step g u.slot s := by
  funext i
  rw [step,step]
  have e := reportB (g:=g) (s:=s) (u:=u)
  generalize answers g (testOp u).emit s = p at *
  generalize answers g u.slot s = t at *
  cases s i <;> simp [advance,testOp,Op.emit,issue,B,Test.slot,e]

theorem tests : run g s (ts.map testOp) = finish g s (ts.map Test.slot) := by
  induction ts generalizing s
  · rfl
  rename_i u ts ih
  change run g (step g (testOp u).emit s) _ = _
  rw [same,ih]
  rfl

theorem flip (c : Covers g) : run g (flag x b) [invert ι] = flag x (!b) := by
  rw [one]
  change step g (testOp (test everybody everybody)).emit (flag x b) = _
  rw [same]
  exact toggle c

theorem closed : run g s (close d) = step g (award d) s := by
  have k : allowed (A true everybody d).emit flush := by simp [allowed,A,Op.emit,issue,everybody,flush]
  have a : (B false (nobody : Mask ι) nobody).emit = rest flush := rfl
  change step g (B false nobody nobody).emit (step g (A true everybody d).emit s) = _
  rw [a,fuse_step k]
  rfl

theorem retire (c : Covers g) : run g (showAt x y) (close d) =
    enroll (fun i => x i && (y i || !d i)) := by
  rw [closed,award_step c]
  congr 1
  funext i
  simp [enabled,free,showAt]
  cases x i <;> cases y i <;> simp

end Pinwheel.Collective.Flow.Core
