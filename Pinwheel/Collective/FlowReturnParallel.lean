import Pinwheel.Collective.FlowReturnSix
import Pinwheel.Collective.FlowGrant

/-! Two providers in one slot. The same job is considered twice, independently. -/
namespace Pinwheel.Collective.Flow.Return

namespace Parallel
open Duplex Admit

variable {n i j k : Nat} {p : States Nat} {e f : Graph} {x y : Request}

def group (n : Nat) := List.range (n+n)

def load (n : Nat) (x y : Request) : Action Nat :=
  ⟨fun i => if i < n then .left else .right,
   fun i => ⟨decide (i < n) && !(x i),decide (n ≤ i) && !(y (i-n))⟩, Duplex.full⟩

def turn (n : Nat) (e f : Graph) (j : Nat) : Action Nat :=
  ⟨fun i => if i == j then .left else if i == j+n then .right else .silent,
   fun i => ⟨decide (i < n) && conflict e i j,decide (n ≤ i) && conflict f (i-n) j⟩, Duplex.full⟩

def on (p : States Nat) (i : Nat) := !(off (p i))

def Ready (n : Nat) (p : States Nat) (x y : Request) :=
  ∀ i < n, on p i = x i ∧ on p (i+n) = y i

theorem active (s : Phase) (a b : Pair) :
    (!off (update s a Duplex.full b)) =
      (!off s && !((a.left && b.left) || (a.right && b.right))) := by
  rcases a with ⟨l,r⟩
  rcases b with ⟨m,n⟩
  cases s <;> cases l <;> cases r <;> cases m <;> cases n <;> rfl

theorem roles (u : Action Nat) (s : Offer) (side : s ≠ .silent) :
    (offers u p i == s) = (u.offer i == s && on p i) := by
  simp only [offers,state,on]
  split
  · simp_all [Ne.symm side]
  simp_all

theorem first (pos : 0 < n) :
    vote (group n) (load n x y) initial = ⟨true,true⟩ := by
  simp only [vote,Pair.mk.injEq,List.any_eq_true]
  refine ⟨⟨0,List.mem_range.mpr (by omega),?_⟩,⟨n,List.mem_range.mpr (by omega),?_⟩⟩
  all_goals simp [offers,state,initial,off,load,pos]

theorem started :
    Ready n (next (group n) (load n x y) initial) x y := by
  intro i h
  have pos : 0 < n := by omega
  have m : n ≤ i+n := by omega
  simp only [on,next,first pos]
  simp only [load,active]
  simp [initial,off,h,m,Nat.not_lt.mpr m,Nat.not_le.mpr h]

theorem choice (h : j < n) :
    vote (group n) (turn n e f j) p = ⟨on p j,on p (j+n)⟩ := by
  simp only [vote,Pair.mk.injEq]
  constructor <;> apply Bool.eq_iff_iff.mpr
  all_goals simp only [List.any_eq_true,roles _ _ (by decide : Offer.left ≠ .silent),
    roles _ _ (by decide : Offer.right ≠ .silent),Bool.and_eq_true,beq_iff_eq,turn,group,List.mem_range]
  all_goals grind

def Eligible (n k : Nat) (e f : Graph) (x y : Request) (p : States Nat) :=
  Ready n p (Repair.eligible e x k) (Repair.eligible f y k)

theorem advance (live : Eligible n k e f x y p) (h : k < n) :
    Eligible n (k+1) e f x y (next (group n) (turn n e f k) p) := by
  intro i a
  have b : n ≤ i+n := by omega
  simp only [on,next,choice h]
  simp only [turn,active]
  simp only [show ∀ m, (!off (p m)) = on p m from fun _ => rfl,
      (live k h).1, (live k h).2, (live i a).1, (live i a).2]
  simp [a,b,Nat.not_lt.mpr b,Nat.not_le.mpr a,Repair.next_job]

def jobs (n : Nat) (e f : Graph) (k : Nat) := (List.range k).map (turn n e f)

def stateAt (n : Nat) (x y : Request) :=
  next (group n) (load n x y) initial

def ballot (e f : Graph) (x y : Request) (j : Nat) : Pair :=
  ⟨Repair.eligible e x j j,Repair.eligible f y j j⟩

theorem sweep (bound : k ≤ n) :
    let r := play (group n) (stateAt n x y) (jobs n e f k)
    Eligible n k e f x y r.finish ∧ r.words = (List.range k).map (ballot e f x y) := by
  induction k
  · have z (d : Graph) (u : Request) : Repair.eligible d u 0 = u := by
      funext i
      simp [Repair.eligible,greedy,admit,blocked]
    simp only [Eligible,z]
    exact ⟨started,rfl⟩
  rename_i k ih
  obtain ⟨ready,words⟩ := ih (by omega)
  have h : k < n := bound
  rw [show jobs n e f (k+1) = jobs n e f k ++ [turn n e f k] by simp [jobs,List.range_succ]]
  simp only [concat,chain,play,List.range_succ,List.map_append,List.map_singleton,words]
  exact ⟨advance ready h,by rw [choice h,(ready k h).1,(ready k h).2]; rfl⟩

def vacant (n : Nat) (e f : Graph) (x y : Request) (j : Nat) :=
  j ∉ greedy e x n ∧ j ∉ greedy f y n

/-- Every job appears at both providers. Silence means two independent refusals.
The default vacancy is n when every job found a provider. -/
theorem joint :
    idle (group n) (load n x y) (jobs n e f n) = vacant n e f x y := by
  funext j
  apply propext
  unfold idle vacant
  rw [show next (group n) (load n x y) initial = stateAt n x y from rfl,(sweep (Nat.le_refl n)).2]
  rcases Nat.lt_or_ge j n with h|h
  · simp [used,List.getElem?_map,List.getElem?_range h,Sounded,ballot,Repair.eligible,member _ _ h]
  have no (d : Graph) (u : Request) : j ∉ greedy d u n := fun m => Nat.not_lt_of_le h ((maximal d u n j).mp m).1
  simp [used,List.getElem?_map,List.getElem?_eq_none (show (List.range n).length ≤ j by simpa),no]

end Parallel

end Pinwheel.Collective.Flow.Return
