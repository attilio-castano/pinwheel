import Pinwheel.Collective.FlowMacro

/-! What the compiler has to check before the first exceptional contact.
One ordered slot known to have no A pulse erases the 4 versus 5 ambiguity. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s : Pool ι} {p : States ι} {r v : Report ι}
  {w u : List (Action ι)} {i : ι}
variable {q : States ι} {a : Action ι}

def synced (p q : States ι) := ∀ i, reduce (p i) = reduce (q i)

def align (a : Action ι) := Legal a ∧ ∀ i, a.offer i ≠ .left

def Checked (w : List (Action ι)) :=
  Valid w ∨ ∃ u a v, w = u ++ a::v ∧ Valid u ∧ align a

theorem synced.drop (h : synced p q) : forget p = forget q := by
  funext i
  have e := h i
  unfold forget
  cases x : p i <;> cases y : q i <;> grind [reduce,hold]

theorem same_vote (h : forget p = forget q) : vote g a p = vote g a q := by
  rw [←project_answers,h,project_answers]

theorem synced.step (h : synced p q) : synced (next g a p) (next g a q) := by
  intro i
  rw [next,next,same_vote h.drop]
  exact after (h i) _ _ _

theorem synchronized (h : align a) (e : forget p = forget q) : synced (next g a p) (next g a q) := by
  have no : (vote g a q).left = false := by
    rw [←project_answers]
    simp [answers,send]
    have := h.2
    grind
  have ok := h.1.ordered g (forget q)
  rw [project_answers] at ok
  intro i
  rw [next,next,same_vote e]
  have m := congrFun e i
  unfold forget at m
  cases x : p i <;> cases y : q i <;> grind [reduce,hold,update,ordered]

def firstReport (z : Pair) (u : Action ι) (s b : Pool ι) (m : Report ι) : Report ι :=
  ⟨m.finish,z::m.words,fun i => (send u s i != .silent).toNat+m.offers i,
   fun i => (!free (b i)).toNat+m.holds i⟩

theorem report_cons : report (play g p (a::w)) = firstReport (vote g a p) a
    (forget p) (forget (next g a p)) (report (play g (next g a p) w)) := by
  simp only [firstReport,report,project_send,project_hold,play]
  rfl

theorem report_synced (e : synced p q) : report (play g p w) = report (play g q w) := by
  induction w generalizing p q
  · simp [report,play,e.drop]
  rename_i a w ih
  have k := e.step (g:=g) (a:=a)
  rw [report_cons,report_cons (p:=q),same_vote e.drop,e.drop,k.drop,ih k]

theorem calibrated (h : align a) (e : forget p = forget q) :
    report (play g p (a::w)) = report (play g q (a::w)) := by
  have k := synchronized (g:=g) h e
  rw [report_cons,report_cons (p:=q),same_vote e,e,k.drop,report_synced k]

theorem certified (h : Checked w) : Realizes g s w (report (play g (encode s) w)) := by
  intro p e
  have m := e.trans (decode_encode (s:=s)).symm
  rcases h with z|⟨u,a,v,rfl,z,y⟩
  · exact continuation z m
  have h := continuation (g:=g) z m
  have b := calibrated (g:=g) (w:=v) y (congrArg Report.finish h)
  rw [concat,concat g (encode s),join_report,join_report,h,b]

end Pinwheel.Collective.Flow
