import Pinwheel.Collective.ValuationChain

/-! Lift the chain programs to every staircase without increasing its area. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}
variable {p : Gauge α} {f : List Nat → α} {r : Nat → α}

theorem Gauge.transfer {x y w v s t : α} (e : p.plus x w = p.plus y v)
    (h : p.plus v s = p.plus w t) : p.plus x s = p.plus y t := by
  apply p.cancel (c:=w)
  rw [p.exchange x s w,e,p.assoc,h,←p.assoc,p.exchange y w t]

theorem charge : evaluate (bs::ms) (x::xs) = score bs x + evaluate ms xs := by
  simp [evaluate]

theorem funds (u : n ≤ k+1) : ∃ b : Bool, ∃ m ≤ k, n = b.toNat + m := by
  cases n
  · exact ⟨false,0,Nat.zero_le _,rfl⟩
  rename_i n
  exact ⟨true,n,by omega,by simp [Nat.add_comm]⟩

theorem shift (a : 1 ≤ d) (v : Modular p k d f) (z : Steps p k d f) (u : n ≤ k) :
    ∃ ms, Panel k d ms ∧ ∀ xs, Shape k d xs →
      p.plus (f xs) (p.value n) = p.plus (f (flat 1 k)) (p.value (evaluate ms xs)) := by
  induction k generalizing f n
  · refine ⟨[],by simp [Panel],?_⟩
    intro xs h
    rw [List.eq_nil_of_length_eq_zero h.1,show n = 0 by omega]
    rfl
  rename_i k ih
  obtain ⟨b,m,q,t⟩ := funds u
  obtain ⟨bs,l,s⟩ := chain z.first b
  obtain ⟨ms,w,c⟩ := ih (v.restrict a) z.restrict q
  refine ⟨bs::ms,⟨congrArg Nat.succ w.1,?_⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨l,w.2⟩
  intro xs h
  cases xs
  · exact (Nat.succ_ne_zero k h.1.symm).elim
  rename_i x xs
  have y := Gauge.transfer (v.split a h) (s x h.head.1 h.head.2)
  rw [t,p.linear,←p.assoc,y,p.exchange,c xs h.tail,p.assoc,p.comm (p.value (evaluate ms xs)),
    ←p.linear,←charge]
  simp only [slice,flat,List.replicate_succ]

def Computes (p : Gauge α) (k d : Nat) (f : List Nat → α) : Prop :=
  ∃ ms, Panel k d ms ∧ ∀ xs, Shape k d xs → f xs = p.value (evaluate ms xs)

theorem synthesis (a : 1 ≤ d) (v : Modular p k d f) (z : Steps p k d f)
    (u : ∃ n ≤ k, f (flat 1 k) = p.value n) : Computes p k d f := by
  obtain ⟨n,h,t⟩ := u
  obtain ⟨ms,w,c⟩ := shift a v z h
  refine ⟨ms,w,fun xs l => ?_⟩
  apply p.cancel (c:=p.value n)
  rw [c xs l,t,p.comm]

end Pinwheel.Collective.Valuation
