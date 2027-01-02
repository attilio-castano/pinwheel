import Pinwheel.Collective.SwitchForward

/-! Normalize the BUSY date by the public schedule. It determines the action on all live copies. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}
  {F G : Nat → Nat}

def extend (n : Nat) (g δ : Nat → Nat) (t : Nat) : Nat :=
  g (t % (n+1)) + (δ (t % (n+1)) + t / (n+1)) * (n+1)

def action (n : Nat) (w : List Frame) := extend n
  (fun i => (SelfClock.run (n+1) (some i) w).1.getD 0)
  (fun i => (SelfClock.run (n+1) (some i) w).2)

theorem copies (g δ : Nat → Nat) (hi : i ∈ labels n) (s : Nat) :
    extend n g δ (i+s*(n+1)) = g i+(δ i+s)*(n+1) := by
  have lt := Nat.lt_succ_of_le (label.mp hi).2
  simp [extend,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_right _ _ (by omega : 0 < n+1),Nat.div_eq_of_lt lt]

theorem word_action (ready : ∀ i ∈ labels n, ∃ j ∈ labels n, ∃ r, Maps (n+1) w i j r) :
    Acts n w (action n w) := by
  intro i hi
  obtain ⟨j,hj,r,h⟩ := ready _ hi
  refine ⟨j,hj,r,h,?_⟩
  intro s
  unfold Maps Leads at h
  simp [action,copies _ _ hi,h]

theorem Acts.unique (a : Acts n w F) (b : Acts n w G) (hi : i ∈ labels n) (s : Nat) :
    F (i+s*(n+1)) = G (i+s*(n+1)) := by
  obtain ⟨j,_,r,h,f⟩ := a _ hi
  obtain ⟨k,_,t,p,g⟩ := b _ hi
  unfold Maps Leads at h p
  obtain ⟨e,rfl⟩ := Prod.mk.inj (h.symm.trans p)
  obtain rfl := Option.some.inj e
  rw [f,g]

theorem Acts.date {W : Nat} {p : Program.StreamingReady.Program} {h : Pipeline.Execution a p}
    {cfg : Cycle.Profile} (job : Acts n w F) (hi : i ∈ labels n)
    (bus : Bus (n+1) W cfg h f (fill i :: w)) (on : Sink.On cfg h f Sink.idle (w.length+2))
    (serve : ∀ u, origin cfg w f ≤ u → u < origin cfg w f + (F i / (n+1)+1)*cfg.stride →
      cfg.matchAt h u = true)
    (halt : p.fetch 1 = some .halt) :
    Reply h (origin cfg w f + F i*W + cfg.hi.val + 4) := by
  obtain ⟨j,hj,r,act,out⟩ := job i hi
  have eq : F i = j+r*(n+1) := by simpa using out 0
  have lt := Nat.lt_succ_of_le (label.mp hj).2
  rw [eq,Nat.add_mul_div_right _ _ (by omega : 0 < n+1),Nat.div_eq_of_lt lt,Nat.zero_add] at serve
  have result := act.reply bus (Nat.lt_succ_of_le (label.mp hi).2) lt on serve halt
  rw [eq,Nat.add_mul,Nat.mul_assoc r, bus.1.size,← Nat.add_assoc]
  exact result

end Pinwheel.Collective.Switch
