import Pinwheel.Collective.SelfClockFrame

/-! Primitive moves and the price of reversing order. -/
namespace Pinwheel.Collective.SelfClock

variable {K i j a b d n r t s k x y z : Nat}
  {q u v : Option Nat} {c : Frame} {w l h : List Frame}

def shut (i : Nat) : Frame := ⟨fun k => k != i,fun _ => false⟩

def fill (j : Nat) : Frame := ⟨fun _ => true,fun k => k == j⟩

def jump (i j : Nat) : Frame := ⟨fun k => k != i,fun k => k == j⟩

def move (i j : Nat) :=
  if j < i then [shut i, fill j] else if i = j then [] else [jump i j]

theorem unique (hj : j < K) (hb : b ≤ j)
    (h : ∀ i, forced c i = true ↔ i = j) : seek K c b = some j := by
  cases eq : seek K c b
  · exact False.elim (by simpa [(h j).mpr rfl] using missed.mp eq j hj hb)
  · have ⟨_,_,hg,hd⟩ := found eq
    exact congrArg some ((h _).mp (by simp [forced,hg,hd]))

theorem shut_empty : seek K (shut i) b = none := by
  simp [missed,forced,shut]

theorem fill_hit (hj : j < K) : seek K (fill j) 0 = some j := by
  exact unique hj (Nat.zero_le _) (by simp [forced,fill])

theorem jump_hit (hj : j < K) (h : i < j) :
    seek K (jump i j) (i+1) = some j := by
  apply unique hj h
  simp [forced,jump]
  exact Nat.ne_of_gt h

theorem move_price (hj : j < K) : Maps K (move i j) i j (fee i j) := by
  simp only [move,fee,Maps,Leads]
  split
  · simp only [run,step]
    simp [show (shut i).gate i = false by simp [shut], shut_empty, fill_hit hj, skip]
  · split
    · simp [run, *]
    · have h : i < j := by omega
      simp [run,step,show (jump i j).gate i = false by simp [jump], jump_hit hj h,skip]

theorem move_other (K j : Nat) (h : k ≠ i) : Maps K (move i j) k k 0 := by
  unfold Maps Leads move
  split
  · simp [run,step,shut,fill,h,skip]
  · split <;> simp [run,step,jump,h,skip]

theorem move_size (i j : Nat) : (move i j).length + (if i = 0 then 1 else 0) ≤ 2 := by
  unfold move
  split
  · simp
    split <;> omega
  · split <;> split <;> simp

def stall (i : Nat) : Nat → List Frame
  | 0 => []
  | n+1 => (shut i)::(List.replicate n (shut i) ++ [fill i])

theorem drain (K i n : Nat) (hi : i < K) :
    Leads K (List.replicate n (shut i) ++ [fill i]) none (some i) n := by
  unfold Leads
  induction n
  · simp [run,step,fill_hit hi,skip]
  · simp [List.replicate_succ, run,step,shut_empty,skip, Nat.add_comm, *]

theorem stall_price (hi : i < K) (n : Nat) :
    Maps K (stall i n) i i n := by
  cases n
  · rfl
  · rename_i t
    have h := drain K i t hi
    unfold Leads at h
    simp [stall,Maps,Leads,run,step,show (shut i).gate i = false by simp [shut],
        shut_empty,h,skip,Nat.add_comm]

theorem stall_other (K n : Nat) (h : k ≠ i) :
    Maps K (stall i n) k k 0 := by
  have aux : ∀ t, Maps K (List.replicate t (shut i)) k k 0 := by
    intro t
    unfold Maps Leads
    induction t
    · rfl
    · simp [List.replicate_succ,run,step,show (shut i).gate k = true by simp [shut,h],skip, *]
  cases n
  · rfl
  · rename_i t
    rw [stall, ← List.cons_append]
    exact Maps.seq (aux (t+1)) (show Maps K [fill i] k k 0 by rfl)

end Pinwheel.Collective.SelfClock
