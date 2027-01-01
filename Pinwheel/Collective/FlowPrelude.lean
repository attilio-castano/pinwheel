import Pinwheel.Collective.FlowKey
import Pinwheel.Collective.FlowSharedWord

/-! One common prefix for every pair of one-time interfaces, using two initially ready sites. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex Level

variable {a b : Code} {late fine : Bool}

def sites := [false,true]
def cold : States Bool := fun _ => .live
def early : Pair := ⟨true,false⟩
def lateOnly : Pair := ⟨false,true⟩

def Code.can : Code → Bool
  | .forced => true
  | .unforced v _ => v

def Code.must : Code → Bool
  | .forced => true
  | .unforced _ _ => false

def Code.window : Code → Window
  | .forced => .any
  | .unforced _ b => b

def Window.keep : Window → Bool
  | .off => false
  | _ => true

def Window.sleeper : Window → Bool
  | .any | .noVote => false
  | _ => true

def Window.start (late : Bool) (w : Window) : Phase :=
  if !w.sleeper then .live
  else if late then .b7 else if w == .held then .a5 else .a4

/-- The first site is the measuring site. The second is ready throughout. -/
def desired (a b : Code) (late : Bool) :=
  if late then b.window.start true else a.window.start false

def staged (s : Phase) : States Bool := fun i => if i then .live else s

def openBoth (s : Phase) : Action Bool :=
  ⟨fun i => if i then .right else .left,
   fun i => if i then empty else ⟨s == .a5,s == .b7⟩, full⟩

def openA (s : Phase) : Action Bool :=
  ⟨fun i => if i then .left else .silent,
   fun i => if i then empty else ⟨s == .a4,false⟩,full⟩

def prepare (s : Phase) := [openBoth s,rest full,openA s]

theorem prelude (s : Phase) :
    (play sites cold (prepare s)).words = [full,empty,early] ∧
    (prepare s).map Action.keep = [full,full,full] := by
  cases s <;> decide +kernel

theorem desired_ne : desired a b late ≠ .b6 := by
  unfold desired Window.start
  grind

theorem state_ready (s : Phase) (e : s ≠ .b6) :
    (play sites cold (prepare s)).finish = staged s := by
  funext i
  cases i <;> cases s <;> first | contradiction | rfl

theorem start : (play sites cold (prepare (desired a b late))).finish = staged (desired a b late) := by
  exact state_ready _ desired_ne

def Window.listen (late : Bool) (w : Window) : Pair :=
  if late then ⟨false,w == .mark || w == .noVote⟩ else ⟨w == .noVote,false⟩

def probe (a b : Code) (late : Bool) : Action Bool :=
  ⟨fun i =>
      if late then
        if i then (if a.can then .left else .silent)
        else if b.must then .right else .silent
      else
        if i then (if b.can then .right else .silent)
        else if a.must then .left else .silent,
   fun i => if i then (if late then b.window else a.window).listen late else empty,
   ⟨a.window.keep,b.window.keep⟩⟩

def trial (a b : Code) (late : Bool) :=
  event sites (play sites cold (prepare (desired a b late))).finish (probe a b late) empty

theorem trial_votes :
    (trial a b late).votes =
    if late then ⟨a.can,b.must⟩ else ⟨a.must,b.can⟩ := by
  simp only [trial,event,start]
  cases late <;> simp [staged,probe,sites,Duplex.vote,offers,state]
  · cases a <;> cases b.can <;> simp [Code.must,desired,Code.window,Window.start,Window.sleeper,off]
  cases b <;> cases a.can <;> simp [Code.must,desired,Code.window,Window.start,Window.sleeper,off]

def contact (w : Window) (late : Bool) (f c : Pair) : Event Bool :=
  ⟨staged (w.start late),fun i => if i then w.listen late else empty,f,c,empty⟩

theorem trial_eq (a b : Code) (late : Bool) :
    trial a b late = contact (if late then b.window else a.window) late
      (if late then ⟨a.can,b.must⟩ else ⟨a.must,b.can⟩) ⟨a.window.keep,b.window.keep⟩ := by
  rw [←trial_votes]
  unfold trial event contact
  rw [start]
  cases late <;> rfl

end Pinwheel.Collective.Flow.Share
