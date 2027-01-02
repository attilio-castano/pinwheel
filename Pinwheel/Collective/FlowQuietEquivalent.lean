import Pinwheel.Collective.FlowQuietErase

/-! Erase the rules whose taps are outside the timing bound and
move delays of 3 or 4 back to 2. All driven pins, both addresses and
the answer agree through the entire closed execution. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace Machine
open Program.StreamingReady
open Pipeline (Execution)
open CellRun
open Return

variable (d : Setup) (l : Board) {t : Nat}

def edit : Setup :=
  {d with aRule := (route d l).left.cut, bRule := (route d l).right.cut}

def restore : Board := {l with blockers := fun j i => (l.blockers j i).fix}

theorem uniqueA : (route d l).left.Single := by
  simp [Route.Single,route,Route.left,Edit.left]
  grind

theorem uniqueB : (route d l).right.Single := by
  simp [Route.Single,route,Route.right,Edit.right]
  omega

theorem editedA :
    (route (edit d l) (restore l)).left = (route d l).left.fixed := by
  rfl

theorem editedB :
    (route (edit d l) (restore l)).right = (route d l).right.fixed := by
  rfl

theorem sameJob : selected (edit d l) (restore l) = selected d l := by
  unfold selected Join.firstJob
  rw [editedA,editedB,Route.sameEdge _ (uniqueA d l),Route.sameEdge _ (uniqueB d l),
    Route.sameAllow _ _ (uniqueA d l),Route.sameAllow _ _ (uniqueB d l)]
  rfl

theorem sameReply :
    winner (edit d l) (restore l) = winner d l ∧
    answer (edit d l) (restore l) = answer d l := by
  have won : winner (edit d l) (restore l) = winner d l :=
    congrArg (Search.bookAt d.book) (sameJob d l)
  exact ⟨won,congrArg d.mask.val.testBit won⟩

theorem sameVacancy :
    vacancyTime (edit d l) (restore l) = vacancyTime d l := by
  exact congrArg (fun j => slot (j+1)+(route d l).clock.val) (sameJob d l)

theorem sameTime :
    receiveTime (edit d l) (restore l) = receiveTime d l := by
  change arrived (delays l) d.book (selected (edit d l) (restore l))
    (vacancyTime (edit d l) (restore l)) (winner (edit d l) (restore l)) = _
  rw [sameJob,sameVacancy,(sameReply d l).1]
  rfl

theorem sameWaves (i : Role) : output (edit d l) (restore l) i = output d l i := by
  cases i
  case jobA j =>
    rw [output,output,editedA]
    unfold announce inhibit
    rw [Route.samePosition _ _ (uniqueA d l)]
    rfl
  case jobB j =>
    rw [output,output,editedB]
    unfold announce inhibit
    rw [Route.samePosition _ _ (uniqueB d l)]
    rfl
  case gap => simp only [output,sameVacancy]
  case crew j =>
    simp only [output,choose,sameJob,sameVacancy]
    rfl
  all_goals rfl

theorem Shows.ext {x y : Pins} {a b : Prop} (s : Shows x a b) (u : Shows y a b) :
    x = y := by
  have level := s.1.trans u.1.symm
  have oe : x.enabled = y.enabled := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl|rfl|rfl
    · exact Bool.eq_iff_iff.mpr (s.2.1.trans u.2.1.symm)
    · exact Bool.eq_iff_iff.mpr (s.2.2.1.trans u.2.2.1.symm)
    exact s.2.2.2.trans u.2.2.2.symm
  cases x; cases y; congr

theorem equivalent {s v : History}
    (live : Connected d l (once d) s)
    (new : Connected (edit d l) (restore l) (once (edit d l)) v) :
    (∀ t i, (v t i).pins = (s t i).pins) ∧
    (s 580 .rx).rx.Contents [Comparison.bit (answer (edit d l) (restore l))] ∧
    (v 580 .rx).rx.Contents [Comparison.bit (answer d l)] := by
  obtain ⟨_,_,p,h⟩ := solve d l
  obtain ⟨_,_,q,m⟩ := solve (edit d l) (restore l)
  rw [h _ live,m _ new]
  have a := p.deadline
  have b := q.deadline
  refine ⟨?_,?_,?_⟩
  · intro t i
    have y := q.pins t i
    rw [sameWaves] at y
    exact y.ext (p.pins t i)
  · rw [(sameReply d l).2]
    exact p.retained _ (by omega)
  rw [← (sameReply d l).2]
  exact q.retained _ (by omega)

end Machine

end Pinwheel.Collective.Flow.Quiet
