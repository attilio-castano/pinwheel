import Pinwheel.Collective.FlowReadPair

/-! Change a single bit of a private command. All ordinary reports through
the cut agree. The three-slot readout recovers that bit and keeps both bits. -/
namespace Pinwheel.Collective.Flow.Readout.PairCode

open Duplex

variable {x y : Bool} {t : Nat}

def contact (v : Offer) (a b : Bool) : Action Bool :=
  ⟨fun i => if i then v else .silent,fun i => if i then empty else ⟨a,b⟩,Duplex.full⟩

def write (x : Bool) := [contact .right false x,contact .left true false,
  rest ⟨true,false⟩,contact .left true false]

def phase (x : Bool) := if x then Phase.a4 else Phase.a5

def save (x : Bool) (t : Nat) :=
  write x ++ List.replicate t (Capture.store Bool)

def runAt (x : Bool) (t : Nat) := play pair initial (save x t)
def program (x : Bool) (t : Nat) := save x t ++ code

theorem shift : runAt x (t+1) = chain (runAt x t)
    (play pair (runAt x t).finish [Capture.store Bool]) := by
  rw [runAt,save,List.replicate_succ',←List.append_assoc,concat]
  rfl

theorem phaseAt : (runAt x t).finish = start (phase x) := by
  induction t
  · funext i; cases x <;> cases i <;> rfl
  rename_i t ih
  rw [shift,ih]
  funext i
  cases x <;> cases i <;> rfl

theorem heldBack : report (runAt x t) = report (runAt y t) := by
  induction t
  · cases x <;> cases y <;> first | rfl | (rw [report,report]; congr 1 <;> funext i <;> cases i <;> rfl)
  rename_i t ih
  rw [shift,shift (x:=y),join_report,join_report,ih,phaseAt,phaseAt]
  congr 1
  cases x <;> cases y <;> first | rfl | (rw [report,report]; congr 1 <;> funext i <;> cases i <;> rfl)

theorem aligned : Checked (program x t) := by
  refine .inr ⟨[],_,_,rfl,by simp [Valid],?_⟩
  exact ⟨.inl rfl,fun i => by cases i <;> simp [contact]⟩

theorem bit : Listen.Gives pair (forget initial) (program x t)
    (Screen.enroll (bits (phase x))) (4+t+2) x .early := by
  refine ⟨_,certified aligned,?_,?_⟩
  · change output pair (save x t ++ code) initial = _
    rw [output,Capture.seq]
    change output pair code (runAt x t).finish = _
    rw [phaseAt,reads]
  change Listen.answerAt .early (play pair initial (save x t ++ code)).words _ x
  rw [concat,chain]
  have h : (play pair initial (save x t)).words.length = 4+t := by
    rw [Duplex.size]; simp [save,write]; omega
  refine ⟨⟨x,false⟩,?_,rfl⟩
  rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]
  change (play pair (runAt x t).finish code).words[2]? = _
  rw [phaseAt]
  cases x <;> rfl

end Pinwheel.Collective.Flow.Readout.PairCode
