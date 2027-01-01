import Pinwheel.Collective.FlowFour

/-! Four equations on two nested sets. A small independent interpreter
that follows the actual state after every prefix. -/
namespace Pinwheel.Collective.Flow.Four

open Duplex Screen

variable {ι : Type} {g : List ι} {i j : ι} {s : Pool ι}
  {x y a d : Mask ι} {b : Bool}

abbrev State (ι : Type) := Mask ι × Mask ι

def view (s : Pool ι) : State ι :=
  (fun i => s i != .early, fun i => s i == .late)

def next (g : List ι) (r : State ι) : Cmd ι → State ι
  | .question a => (r.1,if yes g r.1 r.2 a then r.1 else nobody)
  | .protect a => (r.1,if yes g r.1 r.2 a then
      fun i => r.2 i || (r.1 i && !a i) else r.2)
  | .wake => (if yes g r.1 r.2 everybody then r.1 else everybody,r.2)
  | .retire => (r.2,r.2)

variable {w : List (Cmd ι)} {p : Cmd ι}

theorem restore : showAt (view s).1 (view s).2 = s := by
  funext k
  cases e : s k <;> simp [showAt,view,e]

theorem encoded : view (enroll x) = (x,nobody) := by
  apply Prod.ext <;> funext k <;> cases e : x k <;> simp [view,enroll,showAt,nobody,e]

theorem offered : yes g (view s).1 (view s).2 a = any g s a := by
  unfold yes any
  congr 1
  funext k
  cases e : s k <;> simp [offer,view,e,free]

theorem late : (answers g (Core.B b a d).emit s).right = any g s a := by
  exact late_vote (v:=⟨a,d⟩) (pay:=false)

theorem ask_eq : view (run g s [.question a]) = next g (view s) (.question a) := by
  rw [one,next,offered]
  apply Prod.ext <;> funext i <;> cases e : s i <;> cases z : any g s a <;>
    simp only [view,step,advance,e,lower,Core.query,late,z] <;>
    simp [Core.Op.emit,Core.B,issue,e,nobody,everybody] <;> rfl

theorem protect_eq : view (run g s [.protect a]) = next g (view s) (.protect a) := by
  rw [one,next,offered]
  apply Prod.ext <;> funext i <;> cases e : s i <;> cases z : any g s a <;>
    simp only [view,step,advance,e,lower,late,z] <;>
    simp [Core.Op.emit,Core.B,issue,e,opposite] <;> cases a i <;> rfl

theorem wake_eq : view (run g s [.wake]) = next g (view s) .wake := by
  rw [one,next,offered]
  apply Prod.ext <;> funext i <;> cases e : s i <;> cases z : any g s everybody <;>
    simp only [view,step,advance,e,lower,Core.hear,z] <;>
    simp [Core.Op.emit,Core.breathe,Core.A,issue,e,nobody,everybody] <;> rfl

theorem retire_eq (c : Covers g) : view (run g s [.retire]) = next g (view s) .retire := by
  have h (k : ι) (e : s k = .ready) : any g s everybody = true :=
    any_iff.mpr ⟨k,c k,e,rfl⟩
  have z (k : ι) : step g (lower .retire).emit s k = if s k = .late then .late else .early := by
    change step g (issue false false ⟨everybody,everybody⟩) s k = _
    rw [change]
    cases e : s k
    · rw [h k e]; rfl
    · rfl
    · rfl
  rw [one,next]
  apply Prod.ext <;> funext i <;> simp only [view,z] <;> cases s i <;> rfl

theorem model (c : Covers g) : view (run g s w) = w.foldl (next g) (view s) := by
  induction w generalizing s
  · rfl
  rename_i a w ih
  rw [show a :: w = [a] ++ w by rfl,thenDo,ih,List.foldl_append]
  cases a
  · rw [ask_eq]; rfl
  · rw [protect_eq]; rfl
  · rw [wake_eq]; rfl
  · rw [retire_eq c]; rfl

end Pinwheel.Collective.Flow.Four
