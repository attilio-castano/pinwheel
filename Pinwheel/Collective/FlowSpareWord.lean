import Pinwheel.Collective.FlowSpare

/-! Words for the three local roles. An integer mask names target, control
and spare from low to high. The outside mask includes all bystanders. -/
namespace Pinwheel.Collective.Flow.Spare

open Screen Four

def localSet (k : Nat) : Mask (Option Role)
  | some .target => k.testBit 0
  | some .control => k.testBit 1
  | some .spare => k.testBit 2
  | none => false

def Q (k : Nat) := Cmd.question (localSet k)
def P (k : Nat) := Cmd.protect (localSet k)
def U := Cmd.question (ι:=Option Role) everybody
def R (k : Nat) := Cmd.protect (opposite (localSet k))

def move (k t : Nat) := [Q k,U,P k,.wake,R t,.retire,Q 0]

def route : List (Cmd (Option Role)) :=
  [Q 2,U,P 1,P 2,.wake,R 4,.retire,Q 0,
   Q 1,Q 4,U,P 4,.wake,R 4,.retire,Q 0,
   Q 4,U,P 4,.wake,R 3,.retire,Q 0]

def firstTry := route ++ move 1 4 ++ move 2 1 ++ move 4 2

def viaMoves := route ++ move 2 4 ++ move 1 2 ++ move 4 1

theorem wrong : test firstTry = false := by
  decide +kernel

theorem opposite_choice : passes names firstTry (data false false) (data false true) = true := by
  decide +kernel

theorem original : test viaMoves = true := by
  decide +kernel

theorem slots : viaMoves.length = 44 := by
  rfl

end Pinwheel.Collective.Flow.Spare
