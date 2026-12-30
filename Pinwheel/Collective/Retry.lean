import Pinwheel.Collective.Fuel
import Pinwheel.Collective.Orientation

/-! Counterfactual guard. On a failed raw test when q=1, repeat
two clocks of low. All other cases use the ordinary rule. -/
namespace Pinwheel.Collective.Retry

open Cycle

def tick (p repeatLow q : Nat) (x : Bool) :=
  if !x && q == 1 then repeatLow else Cycle.tick p q x

def act (p repeatLow q : Nat) (w : List Bool) := w.foldl (tick p repeatLow) q

def charge (p q : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (q == 0 && b).toNat + charge p (tick p 2 q b) bs

variable {p q n k : Nat} {u v : List Bool}

theorem append (p d q : Nat) (u v : List Bool) :
    act p d q (u++v) = act p d (act p d q u) v := by
  exact List.foldl_append

theorem bill (p q : Nat) (u v : List Bool) :
    charge p q (u++v) = charge p q u + charge p (act p 2 q u) v := by
  induction u generalizing q
  · simp [charge,act]
  rename_i b u ih
  rw [List.cons_append,charge,charge,ih,Nat.add_assoc]
  rfl

theorem pass (p d q n : Nat) : act p d q (on n) = Cycle.act p (on n) q := by
  induction n generalizing q
  · rfl
  rename_i n ih
  rw [on,List.replicate_succ]
  exact ih _

theorem quiet (p : Nat) (le : n ≤ q) : charge p q (on n) = 0 := by
  induction n generalizing q
  · rfl
  rename_i n ih
  rw [on,List.replicate_succ,charge]
  have hit : (q == 0 && true).toNat = 0 := by simp [show q ≠ 0 by omega]
  rw [hit,Nat.zero_add]
  exact ih (by simp [tick,Cycle.tick,show q ≠ 0 by omega]; omega)

theorem once (lt : q < n) (le : n ≤ p) : charge p q (on n) = 1 := by
  induction q generalizing n
  · cases n
    · omega
    rename_i n
    rw [on,List.replicate_succ,charge]
    change 1 + charge p (p-1) (on n) = 1
    rw [quiet p (by omega)]
  rename_i q ih
  cases n
  · omega
  rename_i n
  rw [on,List.replicate_succ,charge]
  change 0 + charge p q (on n) = 1
  rw [Nat.zero_add,ih (by omega) (by omega)]

def frame (k : Nat) (b : Bool) := on (k-1) ++ [b]

def move (k q : Nat) (b : Bool) :=
  if q < k-1 then q+1 else if q = k-1 then (if b then k else 0) else (if b then 0 else 2)

def fee (k q : Nat) (b : Bool) :=
  if q < k-1 ∨ (q = k-1 ∧ b) then 1 else 0

def run (k q : Nat) (w : List Bool) := w.foldl (move k) q

def cost (k q : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => fee k q b + cost k (move k q b) bs

def raw (k : Nat) (w : List Bool) := w.flatMap (frame k)

theorem framed (hk : 3 ≤ k) (limit : q ≤ k) (b : Bool) :
    act (k+1) 2 q (frame k b) = move k q b ∧
    charge (k+1) q (frame k b) = fee k q b ∧ move k q b ≤ k := by
  rw [frame,append,bill,pass]
  by_cases lt : q < k-1
  · rw [cross lt (by omega),once lt (by omega)]
    have eq : k+1+q-(k-1) = q+2 := by omega
    simp [eq,move,fee,lt,act,tick,Cycle.tick,charge]
    omega
  rw [short _ (by omega),quiet _ (by omega)]
  have pair : q = k-1 ∨ q = k := by omega
  rcases pair with rfl | rfl
  · cases b <;> simp [move,fee,act,tick,Cycle.tick,charge]
  cases b <;> simp [show q-(q-1) = 1 by omega,move,fee,act,tick,Cycle.tick,
    charge,show q ≠ q-1 by omega,show ¬ q < q-1 by omega]
  omega

theorem join (k q : Nat) (u v : List Bool) :
    run k q (u++v) = run k (run k q u) v := by
  exact List.foldl_append

theorem sum (k q : Nat) (u v : List Bool) :
    cost k q (u++v) = cost k q u + cost k (run k q u) v := by
  induction u generalizing q
  · simp [cost,run]
  rename_i b u ih
  rw [List.cons_append,cost,cost,ih,Nat.add_assoc]
  rfl

theorem span (hk : 3 ≤ k) (w : List Bool) : (raw k w).length = k*w.length := by
  induction w
  · simp [raw]
  rename_i b w ih
  change (frame k b ++ raw k w).length = _
  rw [List.length_append,ih,frame,on,List.length_append,List.length_replicate,
    List.length_singleton,List.length_cons,Nat.mul_succ]
  omega

theorem simulate (hk : 3 ≤ k) (limit : q ≤ k) (w : List Bool) :
    act (k+1) 2 q (raw k w) = run k q w ∧
    charge (k+1) q (raw k w) = cost k q w ∧ run k q w ≤ k := by
  induction w generalizing q
  · exact ⟨rfl,rfl,limit⟩
  rename_i b bs ih
  obtain ⟨pos,amount,le⟩ := framed hk limit b
  obtain ⟨x,y,z⟩ := ih le
  rw [show raw k (b::bs) = frame k b ++ raw k bs from rfl,append,bill,pos,amount,x,y]
  exact ⟨rfl,rfl,z⟩

end Pinwheel.Collective.Retry
