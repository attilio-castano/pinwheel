import Pinwheel.Collective.SwitchCapacity
import Pinwheel.Collective.SelfClockMove

/-! Return the previous input from off while sending the next higher input out. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}

def wait (a i t : Nat) := jump i a :: List.replicate t (shut i)

theorem held_off (K i t : Nat) : Leads K (List.replicate t (shut i)) none none t := by
  unfold Leads
  induction t
  · rfl
  · simp [List.replicate_succ,SelfClock.run,step,shut_empty,skip,Nat.add_comm, *]

theorem still (K t : Nat) (ne : j ≠ i) : Maps K (List.replicate t (shut i)) j j 0 := by
  unfold Maps Leads
  induction t
  · rfl
  · simp [List.replicate_succ,SelfClock.run,step,show (shut i).gate j = true by simp [shut,ne],skip, *]

theorem wait_still (K a t : Nat) (ne : j ≠ i) : Maps K (wait a i t) j j 0 := by
  have z := still K t ne
  unfold Maps Leads at z ⊢
  simp [wait,SelfClock.run,step,jump,ne,z,skip]

theorem wait_send (K t : Nat) (lt : a < i) : Leads K (wait a i t) (some i) none (t+1) := by
  have e : seek K (jump i a) (i+1) = none := by
    rw [missed]
    intro j _ hj
    simp [forced,jump,show j ≠ a by omega]
  have h := held_off K i t
  unfold Leads at h ⊢
  simp [wait,SelfClock.run,step,show (jump i a).gate i = false by simp [jump],e,skip,h,Nat.add_comm]

theorem wait_return (t : Nat) (lt : a < i) (hi : i < K) :
    Leads K (wait a i t) none (some a) 0 := by
  have hit : seek K (jump i a) 0 = some a := by
    apply unique (by omega) (by omega)
    simp [forced,jump,Nat.ne_of_lt lt]
  have stay := still K t (Nat.ne_of_lt lt)
  unfold Maps Leads at stay
  simp [Leads,wait,SelfClock.run,step,hit,skip,stay]

end Pinwheel.Collective.Switch
