import Pinwheel.Collective.FlowPeriodicGroup

/-! A truth table on one bit and an arbitrary group vote. Only the
target can change. An empty group uses the single-site instruction. -/
namespace Pinwheel.Collective.Flow.Periodic

open Duplex Screen Binary

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  [DecidableEq ι] {l : List ι} {f : Bool → Bool → Bool}

def gate (i : ι) (l : List ι) (f : Bool → Bool → Bool) : List (Instr ι) :=
  let put := fun a => overwrite (solo i) (fun _ => f a false)
  match l with
  | [] => branch i [] (put true) (put false)
  | j::t => lookup i [] j t (solo i) (fun a b _ => f a b)

def gateCost (k : Nat) := if k = 0 then 1 else 4*k-1

def compute (i : ι) (l : List ι) (f : Bool → Bool → Bool) (x : Mask ι) : Mask ι :=
  fun j => if j = i then f (x i) (l.any x) else x j

theorem gate_ok (p : i ∉ l) :
    result x (gate i l f) = compute i l f x := by
  cases l
  · simp only [gate,result,guard,decideWrite]
    funext k
    cases h : x i <;> simp [overwrite_ok,assign,solo,h,compute]
  rename_i j l
  have e : clearOf (j::l) (solo i) := by
    intro k h
    exact beq_eq_false_iff_ne.mpr (by grind)
  rw [gate,lookup_ok e]
  funext k
  simp [assign,solo,compute]

theorem gate_size : (gate i l f).length = gateCost l.length := by
  cases l
  · rfl
  rename_i j l
  have h := price (i:=i) (j:=j) (r:=[]) (l:=l) (m:=solo i) (f:=fun a b _ => f a b)
  simp only [List.length_cons,List.length_nil,gate,gateCost] at h ⊢
  rw [if_neg (Nat.succ_ne_zero _)]
  omega

def ctrl (j i : ι) := code everybody (gate i [j] Bool.xor)

def atZero (g : List ι) (i : ι) (b : Bool) :=
  code everybody (gate i (g.erase i) fun v q => if q then v else b || !v)

theorem control_ok (c : Covers g) (e : j ≠ i) :
    Does g (enroll x) (ctrl j i) (enroll (controlled j i x)) := by
  have p : compute i [j] Bool.xor x = controlled j i x := by
    funext k
    by_cases r : k = i
    · subst k; cases h : x j <;> simp [compute,controlled,h,at_i]
    cases h : x j <;> simp [compute,controlled,h,r,away r]
  rw [←p,←gate_ok (by simp [Ne.symm e] : i ∉ [j])]
  exact compile c

theorem control_price : (ctrl j i).length = 20 := by
  rfl

theorem edge_price (c : Covers g) :
    (atZero g i b).length = if g.length = 1 then 10 else 20*(g.length-1) := by
  rw [atZero,duration,gate_size,List.length_erase_of_mem (c i),gateCost]
  have := List.length_pos_of_mem (c i)
  split <;> split <;> omega

theorem others (c : Covers g) (n : g.Nodup) :
    (g.erase i).any x = false ↔ x = nobody ∨ x = solo i := by
  have h (k) : k ∈ g.erase i ↔ k ≠ i := by
    by_cases p : k = i
    · simpa [p] using n.not_mem_erase (a:=i)
    exact ⟨fun _ => p,fun _ => (List.mem_erase_of_ne p).mpr (c k)⟩
  simp [←Bool.not_eq_true,List.any_eq_true,h]
  constructor
  · intro e
    cases u : x i
    · left; funext a; unfold nobody; grind
    right; funext a; by_cases z : a = i
    · simp [solo,z,u]
    simp [solo,z,e a z]
  rintro (rfl | rfl) <;> simp [nobody,solo]

theorem edge [DecidableEq (Mask ι)] (c : Covers g) (n : g.Nodup) :
    Does g (enroll x) (atZero g i b) (enroll (InPlace.edit x ⟨nobody,solo i,b⟩)) := by
  let f := fun v q : Bool => if q then v else b || !v
  suffices h : compute i (g.erase i) f x = InPlace.edit x ⟨nobody,solo i,b⟩ by
    rw [←h,←gate_ok n.not_mem_erase]; exact compile c
  have h := others (x:=x) (i:=i) c n
  cases k : (g.erase i).any x
  · rcases h.mp k with rfl | rfl
    · funext a; by_cases e : a = i <;> simp [compute,k,f,InPlace.edit,InPlace.swap,solo,nobody,e]
    have j : solo i ≠ nobody := fun u => Bool.false_ne_true (by simpa [solo,nobody] using (congrFun u i).symm)
    funext a; by_cases e : a = i <;> cases b <;> simp [compute,k,f,InPlace.edit,InPlace.swap,j,e] <;> simp [solo,nobody,e]
  have q : x ≠ nobody ∧ x ≠ solo i := by grind
  funext a
  simp [compute,k,f,InPlace.edit,InPlace.swap,q.1,q.2]
  grind

end Pinwheel.Collective.Flow.Periodic
