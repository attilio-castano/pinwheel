import Pinwheel.Collective.DispatchMargin

/-! A dispatcher can transmit the invited set explicitly and pack all reserve prices
in radix 2^s+1. The joint score side sends a single occupancy bit back. -/
namespace Pinwheel.Collective.Dispatch

open Conversation (frame Tree bit decode cost)

variable {n k s j : Nat} {x : Matrix n s} {a : Pool n} {d e : Plan s}

theorem quoted_size (h : 2*(k+1) ≤ 2^s+1) : (2^s+1)^(k+1) ≤ 2^(s*(k+1)+1) := by
  rw [Nat.pow_succ 2,Nat.pow_mul,Nat.mul_comm _ 2]
  exact extra_price _ _ h

def prices (k s : Nat) := bundle (k+1) (2^s+1) (Nat.succ_pos _)

def quote (h : 2*(k+1) ≤ 2^s+1) (u : Nat → Price s) : Admit.Message (s*(k+1)+1) :=
  Admit.words _ (((prices k s).put (fun t => u t.val)).castLE (quoted_size h))

def recover (z : Admit.Message (s*(k+1)+1)) : Plan s :=
  if b : (unpack z).val < (2^s+1)^(k+1) then fun j =>
    if e : j < k+1 then some ((prices k s).get ⟨(unpack z).val,b⟩ ⟨j,e⟩) else none
  else fun _ => none

theorem pricing (h : 2*(k+1) ≤ 2^s+1) (u : Nat → Price s) (e : j ≤ k) :
    recover (k:=k) (quote h u) j = some (u j) := by
  unfold quote recover
  rw [roundTrip]
  simp only [Fin.val_castLE,Fin.isLt,dif_pos,Fin.eta,Codes.get_put,show j < k+1 by omega]

theorem schedule (p : ∀ j < k, d j = e j) : before x a d k = before x a e k := by
  induction k
  · rfl
  rename_i k ih
  rw [before,before,p _ (Nat.lt_succ_self _),ih fun j y => p j (by omega)]

theorem agree (p : ∀ j ≤ k, d j = e j) : staffed x a d k = staffed x a e k := by
  rw [staffed,staffed,p k (Nat.le_refl _),schedule (e:=e) fun j h => p j (Nat.le_of_lt h)]

def confirm (a : Pool n) (z : Admit.Message (s*(k+1)+1)) : Forum n s :=
  .reply (fun x => staffed x a (recover (k:=k) z) k)
    (.finish fun _ => false) (.finish fun _ => true)

def quoteAll (a : Pool n) (h : 2*(k+1) ≤ 2^s+1) : Forum n s :=
  frame (s*(k+1)+1) (fun j => .inl fun u => quote h u.2 j)
    (fun z => confirm (k:=k) a z)

def brief (n : Nat) (h : 2*(k+1) ≤ 2^s+1) : Forum n s :=
  frame n (fun i => .inl fun u => u.1 i) (fun a => quoteAll a h)

variable {h : 2*(k+1) ≤ 2^s+1}

theorem confirm_ok (u : Choice n s) (z : Admit.Message (s*(k+1)+1)) :
    (confirm (s:=s) (k:=k) a z).read x u = staffed x a (recover (k:=k) z) k := by
  simp [confirm,Tree.read]

theorem quotes : Answers (brief n h) k := by
  intro x u
  rw [brief,decode,quoteAll,decode,confirm_ok]
  exact agree fun _ => pricing h u.2

theorem quotes_depth : (brief n h).depth = n+s*(k+1)+2 := by
  rw [brief,cost (d:=s*(k+1)+1+1)]
  · omega
  intro w
  rw [quoteAll]
  apply cost
  exact fun _ => rfl

end Pinwheel.Collective.Dispatch
