import Pinwheel.Collective.FlowHubPlan

/-! Price an exchange at p and a merge at q. The center reserves
credit for one merge or for the next cycle closure. -/
namespace Pinwheel.Collective.Flow.Hub

open InPlace

variable {α : Type} [DecidableEq α] {z a b x : α} {l : List α}
  {f : α → α} {vacant : Bool} {fuel : Nat}
  {p q : Nat}

def tariff (p q : Nat) (w : List (Step α)) :=
  (w.map fun s => if s.merge then q else p).sum

def reserve (p q : Nat) (z : α) (vacant : Bool) (f : α → α) :=
  if vacant then
    if f z = z then 0 else q
  else
    if f z = z then p else if f (f z) = z then q else 0

def balance (p q : Nat) (z : α) (vacant : Bool) (f : α → α) (l : List α) :=
  (p+q)*l.length + reserve p q z vacant f

def Pays (p q : Nat) (z : α) (vacant : Bool) (f : α → α) (l : List α)
    (v : Successor α) :=
  tariff p q v.op + balance p q z vacant v.state.target v.state.left ≤
    balance p q z vacant f l

theorem pay_skip : Pays p q z vacant f (a::l) ⟨[],f,l⟩ := by
  simp [Pays,tariff,balance,Nat.mul_succ]

theorem pay_resume (h : Good z vacant f (a::l)) (k : f z = z) (w : f a ≠ a) :
    Pays p q z vacant f (a::l) ⟨[⟨a,false⟩],f ∘ swap z a,if vacant then l else a::l⟩ := by
  cases e : vacant
  · have j := h.injective e
    have t : f a ≠ z := fun u => h.distinct (List.mem_cons.mpr (.inl (j (k.trans u.symm))))
    have m : f (f a) ≠ z := fun u => t (j (u.trans k.symm))
    simp [Pays,tariff,balance,reserve,swap,w,t,k,m,Nat.add_comm]
  simp [Pays,tariff,balance,reserve,swap,k,Nat.mul_succ]
  grind

theorem pay_place (r : p ≤ q+q) (k : f z ≠ z) (w : f z ∈ l) :
    Pays p q z vacant f l ⟨[⟨f z,false⟩],f ∘ swap z (f z),l.erase (f z)⟩ := by
  have m : l.length = (l.erase (f z)).length+1 := by
    have e := List.length_pos_of_mem w
    rw [List.length_erase_of_mem w]
    omega
  simp [Pays,tariff,balance]
  rw [m,Nat.mul_succ]
  have e : (f ∘ swap z (f z)) z = f (f z) := by simp [swap]
  simp only [reserve,e,k]
  grind

theorem pay_merge (h : Good z vacant f l) (k : f z ≠ z) (w : f z ∉ l) :
    Pays p q z vacant f l ⟨[⟨f z,true⟩],fixBoth z f,l⟩ := by
  have s := h.outside _ k w
  cases e : vacant
  · exact False.elim (k (h.injective e (by grind)))
  simp [Pays,tariff,balance,reserve,fixBoth,k,Nat.add_comm]

theorem pays {v : Successor α} (r : p ≤ q+q) (h : Good z vacant f l)
    (t : next z vacant f l = some v) : Pays p q z vacant f l v := by
  unfold next at t
  split at t
  · cases l <;> simp at t
    split at t <;> simp at t <;> subst v
    · exact pay_skip
    exact pay_resume h ‹_› (by grind)
  split at t <;> simp at t <;> subst v
  · exact pay_place r ‹_› ‹_›
  exact pay_merge h ‹_› ‹_›

theorem charge (r : p ≤ q+q) (h : Good z vacant f l) :
    tariff p q (trace z vacant fuel f l) ≤ balance p q z vacant f l := by
  induction fuel generalizing f l
  · exact Nat.zero_le _
  rename_i fuel ih
  rw [trace]
  cases e : next z vacant f l
  · exact Nat.zero_le _
  rename_i v
  have k := ih (progress h e).invariant
  have d := pays r h e
  unfold Pays at d
  simp only [tariff,List.map_append,List.sum_append] at k d ⊢
  omega

theorem cost (r : p ≤ q+q) (n : l.Nodup) (c : ∀ x, x ∈ l) :
    tariff p q (plan z l f) ≤ (p+q)*l.length := by
  have m : l.length = (l.erase z).length+1 := by
    have e := List.length_pos_of_mem (c z)
    rw [List.length_erase_of_mem (c z)]
    omega
  unfold plan
  cases e : hole l f
  · apply Nat.le_trans (charge r (initial_state n c (fun _ => permutes n c e)))
    rw [balance,m,Nat.mul_succ]
    simp only [reserve]
    grind
  rename_i a
  dsimp only
  have k := charge (fuel:=2*(l.erase z).length+1) r (initial_state (z:=z) (vacant:=true) (f:=swap z a ∘ f) n c (by simp))
  simp [tariff,balance,reserve] at k
  simp [tariff,m,Nat.mul_succ]
  grind

end Pinwheel.Collective.Flow.Hub
