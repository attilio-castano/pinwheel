import Pinwheel.Collective.FlowDoubleRelease

/-! An A instruction can release B in its quiet window. Count each
choice of time and two renewal bits as one instruction type. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

structure Sched (ι : Type) where
  vote : Core.Op ι
  releaseB : Bool

def Sched.quiet (q : Sched ι) := !q.vote.late && q.releaseB
def Sched.act (q : Sched ι) := if q.quiet then fuse q.vote.emit flush else q.vote.emit

abbrev Kind := Bool × Bool × Bool

def Sched.kind (q : Sched ι) : Kind := (q.vote.late,q.vote.keep,q.quiet)
def cost (v : List (Sched ι)) := v.map Sched.kind

def runs (g : List ι) (s : Mask ι → Pool ι) (v : List (Sched ι)) :=
  fun x => finish g (s x) (v.map Sched.act)

variable {ι : Type} {g : List ι} {q : Sched ι} {v : List (Sched ι)}
  {s : Mask ι → Pool ι} {i j : ι}

theorem still (h : q.vote.late = true) (r : remembers s) :
    remembers (fun x => step g q.act (s x)) := by
  intro x l
  dsimp only [Sched.act,Sched.quiet,h,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false]
  rw [←r x l,step]
  generalize answers g _ _ = p
  cases s x l <;> simp [advance,Core.Op.emit,h,issue] <;> grind

theorem different [DecidableEq ι] (r : remembers s) (e : i ≠ j) (inj : Function.Injective (runs g s v))
    (m : ∃ t ∈ v, t.vote.late = false) : ∃ b t, (false,b,t) ∈ cost v ∧ (b,t) ≠ (false,true) := by
  induction v generalizing s
  · simp at m
  rename_i q v ih
  by_cases a : q.vote.late = true
  · have f : ∃ t ∈ v, t.vote.late = false := by simpa [a] using m
    obtain ⟨b,t,h,p⟩ := ih (still (g:=g) a r) inj f
    exact ⟨b,t,List.mem_cons_of_mem _ h,p⟩
  have l := Bool.eq_false_iff.mpr a
  refine ⟨q.vote.keep,q.quiet,List.mem_map.mpr ⟨q,List.mem_cons_self,by simp [Sched.kind,l]⟩,?_⟩
  intro b
  have z : q.act = both q.vote.speakers q.vote.listeners := by
    simp [Sched.act,(Prod.mk.inj b).2,both,Core.A,Core.Op.emit,l,(Prod.mk.inj b).1]
  apply lost (p:=q.vote.speakers) (d:=q.vote.listeners) (g:=g) r e
  intro x y u
  apply inj
  simp only [runs,List.map_cons,finish_cons,z]
  exact congrArg (fun t => finish g t (v.map Sched.act)) u

theorem strips {p : Pool ι} (l : ∀ t ∈ v, t.vote.late = false) (z : ∀ j, p j ≠ .late) :
    finish g p (v.map Sched.act) = Core.run g p (v.map Sched.vote) := by
  induction v generalizing p
  · rfl
  rename_i q v ih
  have a := l q List.mem_cons_self
  have h : step g q.act p = step g q.vote.emit p := by
    funext j
    have w := z j
    simp only [Sched.act]
    split
    · rw [step,step]
      cases y : p j
      · rfl
      · change (if (answers g q.vote.emit p).left || (q.vote.emit.keep.left && true) then Hold.early else .ready) = _
        simp [advance]
      exact False.elim (w y)
    rfl
  rw [List.map_cons,finish_cons,h]
  change finish _ _ _ = Core.run _ (step _ _ _) _
  apply ih (fun t m => l t (List.mem_cons_of_mem _ m))
  intro j
  have w := z j
  rw [step]
  generalize answers g _ _ = f
  cases t : p j <;> simp [Core.Op.emit,issue,a,advance] <;> grind

end Pinwheel.Collective.Flow.Basis
