import Pinwheel.Collective.SwitchControl

/-! Conditionally move a single phase while keeping both bills equal. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}

def earlier (i j : Nat) : Frame :=
  ⟨fun _ => true,fun k => k == i || k == j⟩

def up (i j : Nat) : Script := [(fill j, jump i j)]

def down (i j : Nat) : Script := [(shut i, shut i), (fill i, earlier i j)]

def send (i j : Nat) : Script :=
  if i < j then up i j else down i j

theorem first (le : b ≤ j) (hj : j < K) (yes : forced c j = true)
    (no : ∀ i, b ≤ i → i < j → forced c i = false) : seek K c b = some j := by
  generalize e : j-b=n
  induction n generalizing b
  · rw [show b=j by omega]
    exact located hj yes
  · rename_i n ih
    rw [pass (no b (Nat.le_refl _) (by omega))]
    exact ih (by omega) (fun i lo hi => no i (by omega) hi) (by omega)

theorem earlier_hit (lt : j < i) (hj : j < K) : seek K (earlier i j) 0 = some j := by
  apply first (Nat.zero_le _) hj (by simp [forced,earlier])
  intro k _ small
  simp [forced,earlier,Nat.ne_of_lt small,Nat.ne_of_lt (Nat.lt_trans small lt)]

theorem up_budget (K i j : Nat) : Budget K (up i j) 1 := by
  apply Budget.one (j:=i)
  · simp [Pull,fill,jump]
  · intro k ne
    simp [fill,jump,ne]

theorem down_budget (K i j : Nat) : Budget K (down i j) 1 := by
  have b : Budget K [(fill i, earlier i j)] 1 := by
    apply Budget.one (j:=j)
    · simp [Pull,fill,earlier]
    · intro k ne
      simp [fill,earlier,ne]
  exact (Budget.same K (shut i)).seq b

theorem send_budget (K i j : Nat) : Budget K (send i j) 1 := by
  unfold send
  split
  · exact up_budget _ _ _
  · exact down_budget _ _ _

theorem send_size (i j : Nat) :
    (send i j).length = if i < j then 1 else 2 := by
  simp only [send]
  split <;> rfl

theorem send_other (K j : Nat) (ne : k ≠ i) : Stable K (send i j) k := by
  unfold send
  split
  · simp [Stable,left,right,up,Maps,Leads,run,step,fill,jump,ne,skip]
  · simp [Stable,left,right,down,Maps,Leads,run,step,fill,earlier,shut,ne,skip]

theorem send_choice (hi : i < K) (hj : j < K) (ne : i ≠ j) :
    Choice K (send i j) i j := by
  unfold send
  split
  · rename_i lt
    have e : move i j = [jump i j] := by simp [move,ne,Nat.not_lt.mpr (Nat.le_of_lt lt)]
    have active := move_price (i:=i) hj
    rw [e] at active
    refine ⟨?_,active⟩
    simp [fee,Nat.not_lt.mpr (Nat.le_of_lt lt)]
    rfl
  · have lt : j < i := by omega
    have zero : Maps K [shut i,fill i] i i 1 := stall_price hi 1
    simp only [Choice,fee,if_pos lt,left,right,down,List.map_cons,List.map_nil]
    refine ⟨zero,?_⟩
    simp [Maps,Leads,run,step,show (shut i).gate i = false by simp [shut],
      shut_empty,earlier_hit lt hj,skip]

end Pinwheel.Collective.Switch
