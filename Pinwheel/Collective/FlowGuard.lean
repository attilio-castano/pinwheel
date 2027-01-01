import Pinwheel.Collective.FlowPivot

/-! A predicate may guard a whole action list rather than a single vote.
Keep both holds during the body. On completion, release B and turn
listeners still free into A holds. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {x d : Mask ι} {s : Pool ι} {u : Action ι} {v : List (Action ι)}
  {w : List (Test ι)} {as : List (Mask ι)}

def enroll (x : Mask ι) := showAt x nobody
def blocked (x : Mask ι) := showAt x everybody
def enabled (s : Pool ι) : Mask ι := fun i => free (s i)
def award (d : Mask ι) : Action ι :=
  ⟨fun _ => .left,fun i => ⟨d i,false⟩,flush⟩

def lock (v : List (Action ι)) := ∀ u ∈ v, u.keep = full
def temporary (v : List (Action ι)) := ∀ u ∈ v, ∀ i, (u.drop i).left = false

def close (v : List (Action ι)) (d : Mask ι) := v ++ [award d]
def guard (w : List (Test ι)) (v : List (Action ι)) (d : Mask ι) :=
  w.map Test.slot ++ close v d

theorem enter : enabled (enroll x) = x := by
  funext j
  simp [enabled,enroll,showAt,nobody,free]
  cases x j <;> rfl

theorem frozen (h : lock v) : finish g (blocked x) v = blocked x := by
  induction v
  · rfl
  rename_i u v ih
  have e : step g u (blocked x) = blocked x := by
    funext j
    simp [step,blocked,showAt,everybody,h _ List.mem_cons_self,full]
    split <;> simp [advance]
  rw [finish_cons,e]
  exact ih fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem accepted (z : Covers g) (e : s i = .ready) :
    (answers g (award d) s).left = true := by
  exact List.any_eq_true.mpr ⟨i,z i,by simp [send,free,e,award]⟩

theorem award_step (z : Covers g) : step g (award d) s =
    enroll (fun i => s i != .early && !(enabled s i && d i)) := by
  funext i
  have f : (answers g (award d) s).right = false := by simp [answers,send,award]; grind
  have a := accepted (d:=d) (i:=i) z (s:=s)
  simp only [step,award,enroll,enabled,showAt,nobody,flush]
  simp only [award,flush] at a f
  have cases' (j : Hold) : j = .ready ∨ j = .early ∨ j = .late := by cases j <;> simp
  rcases cases' (s i) with e|e|e <;> simp [e,advance,free] <;> grind

theorem regular (h : lock v) : Valid (guard w v d) := by
  rw [guard,valid_append,close,valid_append,valid_cons]
  exact ⟨legal,fun _ m => .inl (by rw [h _ m]; rfl),.inl rfl,by simp [Valid]⟩

theorem rolled (z : Covers g) (h : lock v) : finish g (blocked x) (close v d) = enroll x := by
  rw [close,finish_append,frozen h,finish_cons]
  change step _ _ _ = _
  rw [award_step z]
  congr 1
  funext j
  simp [enabled,blocked,showAt,everybody,free]
  cases x j <;> simp

theorem guarded (z : Covers g) (e : Routes g as w everybody) (h : lock v) :
    finish g (enroll x) (guard w v d) =
      if as.all (seen g x) then finish g (enroll x) (close v d) else enroll x := by
  rw [guard,enroll,finish_append,e.finish z]
  cases as.all (seen g x)
  · exact rolled z h
  rfl

theorem earlier (h : lock v) (q : temporary v) :
    finish g (enroll x) v i = .early ↔ x i = false := by
  suffices f : ∀ s, finish g s v i = .early ↔ s i = .early by
    simp [f,enroll,showAt,nobody]
  induction v
  · exact fun _ => Iff.rfl
  rename_i a v ih
  intro y
  rw [finish_cons,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    (fun _ m => q _ (List.mem_cons_of_mem _ m))]
  rw [step,h _ List.mem_cons_self]
  cases y i <;> simp [advance,q a List.mem_cons_self,full] <;> grind

theorem close_result (z : Covers g) (h : lock v) (q : temporary v) :
    finish g (enroll x) (close v d) =
      enroll (fun i => x i && !(enabled (finish g (enroll x) v) i && d i)) := by
  rw [close,finish_append,finish_cons]
  change step _ _ _ = _
  rw [award_step z]
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [earlier h q]

end Pinwheel.Collective.Flow.Screen
