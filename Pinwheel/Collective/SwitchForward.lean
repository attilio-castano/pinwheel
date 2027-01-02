import Pinwheel.Collective.SwitchBalance
import Pinwheel.Collective.SelfClockByte

/-! The action on all periodic copies of positive phases. A word may only move time forward. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}
  {F G : Nat → Nat}

def Acts (n : Nat) (w : List Frame) (F : Nat → Nat) : Prop :=
  ∀ i ∈ labels n, ∃ j ∈ labels n, ∃ r, Maps (n+1) w i j r ∧
    ∀ u, F (i+u*(n+1)) = j+(r+u)*(n+1)

structure Forward (n : Nat) (F : Nat → Nat) : Prop where
  ahead : ∀ i ∈ labels n, i ≤ F i
  live : ∀ i ∈ labels n, 0 < F i % (n+1)
  period : ∀ i ∈ labels n, ∀ u, F (i+u*(n+1)) = F i + u*(n+1)

theorem ahead_iff (hi : i ∈ labels n) :
    i ≤ j+r*(n+1) ↔ fee i j ≤ r := by
  have := (label.mp hi).2
  cases r
  · simp [fee]
  · rw [Nat.succ_mul]
    unfold fee
    split <;> omega

theorem Acts.forward (h : Acts n w F) : Forward n F := by
  constructor
  · intro i hi
    obtain ⟨j,_,r,a,f⟩ := h _ hi
    have out : F i = j+r*(n+1) := by simpa using f 0
    rw [out]
    exact (ahead_iff hi).mpr a.lower
  · intro i hi
    obtain ⟨j,hj,r,_,f⟩ := h _ hi
    have out : F i = j+r*(n+1) := by simpa using f 0
    rw [out,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (label.mp hj).2)]
    exact (label.mp hj).1
  · intro i hi u
    obtain ⟨j,_,r,_,f⟩ := h _ hi
    have out : F i = j+r*(n+1) := by simpa using f 0
    rw [f,out,Nat.add_mul,Nat.add_assoc]

theorem Acts.seq (a : Acts n w F) (b : Acts n l G) : Acts n (w++l) (G ∘ F) := by
  intro i hi
  obtain ⟨j,hj,r,h,f⟩ := a i hi
  obtain ⟨k,hk,s,t,g⟩ := b j hj
  refine ⟨k,hk,r+s,h.seq t,?_⟩
  intro u
  rw [Function.comp_apply,f,g]
  rw [Nat.add_left_comm s r u,Nat.add_assoc]

theorem Forward.choose (h : Forward n F) :
    ∃ p : Script, Passive p ∧
      edits (n+1) p = (support (labels n) (fun i => F i % (n+1))).length ∧
      Prices (n+1) p (labels n) (fun i => F i % (n+1)) (fun i => F i / (n+1)) := by
  have closed := panel (n:=n) (g:=fun i => F i % (n+1))
    (fun i hi le => ⟨h.live i (label.mpr ⟨hi,le⟩),Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))⟩)
  have order : (0 :: labels n).Pairwise (· < ·) := by
    simpa [labels,List.range'_succ] using List.pairwise_lt_range' (s:=0) (n:=n+1)
  have yes := (prices_iff (δ:=fun i => F i / (n+1)) closed (by omega) order).mpr
  have price : ∀ i ∈ labels n, fee i (F i % (n+1)) ≤ F i / (n+1) := by
    intro i hi
    rw [← ahead_iff hi,Nat.mod_add_div']
    exact h.ahead i hi
  obtain ⟨p,safe,use,budget,_⟩ := yes price
  exact ⟨p,safe,budget,use⟩

theorem forward_iff : Forward n F ↔ ∃ w, Acts n w F := by
  constructor
  · intro h
    obtain ⟨p,_,_,tables⟩ := h.choose
    refine ⟨right p,?_⟩
    intro i hi
    have good : F i % (n+1) ∈ labels n := label.mpr
      ⟨h.live i hi,Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))⟩
    refine ⟨_,good,_,(tables i hi).2,?_⟩
    intro u
    rw [h.period i hi,Nat.add_mul,← Nat.add_assoc,Nat.mod_add_div']
  · rintro ⟨_,h⟩; exact h.forward

end Pinwheel.Collective.Switch
