import Pinwheel.Collective.FlowPeriodicGate

/-! Close the proof under composition. The marker stream can be fixed
even in length by padding with identity frames. -/
namespace Pinwheel.Collective.Flow.Periodic

open Colors Screen Duplex Binary

variable {ι α : Type} {g : List ι} {i j : ι} {x y : Mask ι} {b : Bool}
  {w v : List (Bool × Mask ι)} {k t n : Nat} {l : List α}
  {u : α → List (Bool × Mask ι)}

def Follows (w : List (Bool × Mask ι)) := ∃ k, w.map Prod.fst = rhythm k

theorem length_of (h : w.map Prod.fst = rhythm k) : w.length = 5*k := by
  have d := congrArg List.length h
  simpa [rhythm,List.length_flatten,List.map_replicate,List.sum_replicate_nat,Nat.mul_comm] using d

theorem Follows.thenDo (a : Follows w) (c : Follows v) : Follows (w++v) := by
  obtain ⟨p,r⟩ := a
  obtain ⟨q,s⟩ := c
  exact ⟨p+q,by simp [r,s,rhythm,←List.flatten_append]⟩

theorem Follows.fold (e : ∀ i, Follows (u i)) : Follows (l.flatMap u) := by
  induction l
  · exact ⟨0,rfl⟩
  rename_i i l ih
  exact (e i).thenDo ih

theorem Follows.word [DecidableEq ι] (m : Mask ι) (us : List (Instr ι)) :
    Follows (code m us) := by
  exact ⟨_,markers⟩

theorem follows_route [DecidableEq ι] :
    Follows (route ctrl (atZero g) g y b) := by
  unfold route
  cases g.filter y
  · exact ⟨0,rfl⟩
  rename_i i l
  have h : Follows (shift ctrl i l) := Follows.fold (u:=ctrl i) (fun _ => Follows.word _ _)
  exact (h.thenDo (Follows.word _ _)).thenDo h

def idle [DecidableEq ι] : Nat → List (Bool × Mask ι)
  | 0 => []
  | k+1 => code everybody [] ++ idle k

def pad [DecidableEq ι] (k : Nat) (w : List (Bool × Mask ι)) :=
  w ++ idle (k-w.length/5)

variable [DecidableEq ι]

theorem same (c : Covers g) : Does g (enroll x) (idle k) (enroll x) := by
  induction k
  · exact Moves.nil
  rename_i k ih
  exact (compile (x:=x) (us:=[]) c).thenDo ih

theorem idle_clock : (idle (ι:=ι) k).map Prod.fst = rhythm k := by
  induction k
  · rfl
  rename_i k ih
  rw [idle,List.map_append,markers,ih]
  rw [rhythm,rhythm,←List.flatten_append,List.replicate_append_replicate,show ([] : List (Instr ι)).length + 1 + k = k+1 by simp [Nat.add_comm]]
  rfl

theorem padded (h : Follows w) (e : w.length ≤ 5*t) :
    (pad t w).map Prod.fst = rhythm t := by
  obtain ⟨k,h⟩ := h
  have h' := length_of h
  rw [pad,List.map_append,h,idle_clock,rhythm,rhythm,←List.flatten_append,List.replicate_append_replicate]
  rw [show k+(t-w.length/5)=t by omega]
  rfl

end Pinwheel.Collective.Flow.Periodic
