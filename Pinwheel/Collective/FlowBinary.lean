import Pinwheel.Collective.FlowListenRole
import Pinwheel.Collective.FlowMarkerBound

/-! One public bit chooses which marker to keep. Each site independently
chooses one time for both offering and listening. Use the ordering test
on reachable inputs, without rejecting a mask merely because it can offer B. -/
namespace Pinwheel.Collective.Flow.Binary

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  {s u r : Pool ι} {w v : List (Bool × Mask ι)}

def A (m : Mask ι) := (false,m)
def B (m : Mask ι) := (true,m)

def emit (op : Bool × Mask ι) : Action ι :=
  ⟨fun i => if op.2 i then .right else .left,
   fun i => ⟨!op.2 i,op.2 i⟩,⟨!op.1,op.1⟩⟩

def Does (g : List ι) (s : Pool ι) (w : List (Bool × Mask ι)) (y : Pool ι) :=
  Moves g s (w.map emit) y

def pack (x : Mask ι) (b : Bool) : Pool ι := fun i =>
  if x i then .late else if b then .ready else .early

theorem Does.thenDo (a : Does g s w u) (h : Does g u v r) : Does g s (w++v) r := by
  rw [Does,List.map_append]
  exact Moves.trans a h

theorem ready_or_late {f c d : Pair} {u : Phase} (h : hold u ≠ .early) :
    hold (Duplex.update u f c d) = advance (hold u) f c d := by
  cases u <;> grind [hold,Duplex.update,advance]

theorem happens_where {a : Action ι}
    (h : ordered (answers g a s) a.keep = true ∨ ∀ i, s i ≠ .early) :
    Realizes g s [a] (run g s [a]) := by
  rintro p rfl
  have e : forget (next g a p) = step g a (forget p) := by
    rw [project_answers] at h
    funext i
    rw [step,project_answers]
    exact h.elim (fun k => (ordered_iff _ _ _).mpr k (p i)) (fun k => ready_or_late (k i))
  rw [report_cons,e,←project_answers]
  simp only [firstReport,report,play,run,e]

theorem happens {a : Action ι} (h : ordered (answers g a s) a.keep = true) :
    Realizes g s [a] (run g s [a]) := by
  exact happens_where (.inl h)

theorem public_bits :
    answers g (emit (b,m)) s = ⟨any g s (opposite m),any g s m⟩ := by
  rw [answers,any,any]
  congr 1 <;> congr 1 <;> funext i <;> unfold send
  all_goals cases free (s i) <;> cases k : m i <;> simp [emit,opposite,k]

theorem issue_A (h : step g (emit (A m)) s = u) : Does g s [A m] u := by
  exact ⟨_,happens (by simp [ordered,emit,A]),h⟩

theorem issue_B (ok : any g s (opposite m) = true ∨ any g s m = false)
    (h : step g (emit (B m)) s = u) : Does g s [B m] u := by
  refine ⟨_,happens ?_,h⟩
  rw [B,public_bits]
  simp [ordered,emit,ok]

theorem heard (c : Covers g) (e : s i = .ready) :
    if m i then any g s m = true else any g s (opposite m) = true := by
  split
  · exact any_iff.mpr ⟨i,c i,e,‹_›⟩
  exact any_iff.mpr ⟨i,c i,e,by simp [opposite]; grind⟩

theorem update (c : Covers g) :
    step g (emit (b,m)) s i =
      match s i with
      | .ready => if m i then .late else .early
      | .early => if b && !any g s (opposite m) then .ready else .early
      | .late => if b || any g s m then .late else .ready := by
  rw [step,public_bits]
  cases e : s i
  · have h := heard (m:=m) c e
    cases t : m i <;> simp [emit,advance,t] at h ⊢ <;> grind
  all_goals simp [emit,advance] <;> grind

theorem ask : any g (pack x b) m = (b && seen g (opposite x) m) := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [any_iff,seen_iff,pack,opposite]
  grind

theorem ballot : any g (enroll x) m = seen g x m := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,seen_iff,enroll,showAt,nobody]

end Pinwheel.Collective.Flow.Binary
