import Pinwheel.Collective.SwitchMove

/-! Route one voter-controlled cycle through the spare phase. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}

def park (x : Nat) : Script := [(shut x,shut x),(fill 0,fill 0)]

def release (x y : Nat) : Frame :=
  ⟨fun k => k != 0,fun k => k == x || k == y⟩

def finish (x y : Nat) : Script := [(jump 0 x,release x y)]

theorem park_budget (K x : Nat) : Budget K (park x) 0 := by
  exact (Budget.same K (shut x)).seq (Budget.same K (fill 0))

theorem park_other (K : Nat) (ne : i ≠ x) : Stable K (park x) i := by
  simp [park,Stable,left,right,Maps,Leads,run,step,shut,fill,ne,skip]

theorem park_both (positive : 0 < x) (hi : x < K) :
    Maps K (left (park x)) x 0 1 ∧ Maps K (right (park x)) x 0 1 := by
  have zero := move_price (i:=x) (j:=0) (K:=K) (by omega)
  simp [move,fee,positive] at zero
  exact ⟨zero,zero⟩

theorem finish_budget (K x y : Nat) : Budget K (finish x y) 1 := by
  apply Budget.one (j:=y)
  · simp [Pull,jump,release]
  · intro k ne
    simp [jump,release,ne]

theorem finish_other (K x y : Nat) (ne : i ≠ 0) :
    Stable K (finish x y) i := by
  simp [finish,Stable,left,right,Maps,Leads,run,step,jump,release,ne,skip]

theorem finish_both (pos : 0 < y) (lt : y < x) (hi : x < K) :
    Maps K (left (finish x y)) 0 x 0 ∧ Maps K (right (finish x y)) 0 y 0 := by
  have hit : seek K (release x y) 1 = some y := by
    apply first pos (by omega) (by simp [forced,release,Nat.ne_of_gt pos])
    intro k _ small
    simp [forced,release,Nat.ne_of_lt small,Nat.ne_of_lt (Nat.lt_trans small lt)]
  have u : (jump 0 x).gate 0 = false := rfl
  have v : (release x y).gate 0 = false := rfl
  simp [Maps,Leads,run,step,left,right,finish,u,v,hit,jump_hit hi (Nat.lt_trans pos lt),skip]

end Pinwheel.Collective.Switch
