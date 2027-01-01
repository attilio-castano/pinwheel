import Pinwheel.Collective.SubscriptionFlex

/-! Test two letters in a single gate. When both are the same, this reduces
to the one-letter demand. The designated primary zero always means wait. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool}

def duet (u a b : Nat) :=
  if a = 0 then none else some (lights u fun j => j == a || j == b)

theorem duet_size {cs : List Bool} (e : duet u a b = some cs) : u = cs.length := by
  unfold duet at e
  split at e
  · contradiction
  rw [←Option.some.inj e]
  exact length_lights.symm

theorem duet_bit :
    accepts (duet u a b) c ↔
      (a = 0 ∧ c = 0) ∨ (a ≠ 0 ∧ 0 < c ∧ c ≤ u ∧ (c = a ∨ c = b)) := by
  unfold duet
  split <;> cases c <;> simp_all [accepts,bit] <;> omega

theorem both (p : a ≤ u) (q : b ≤ u) : extra (duet u a b) ↔ 0 < a ∧ 0 < b ∧ a ≠ b := by
  simp only [extra,duet_bit]
  constructor
  · rintro ⟨d,t,x,y,m⟩
    omega
  intro h
  exact ⟨a,b,by omega,by omega,h.2.2⟩

theorem heard_duet (p : a ≤ u) (q : b ≤ u) (z : a = 0 ↔ b = 0) :
    passes (duet u a b) (signal u c) = true ↔ (a = 0 ∨ a = c) ∨ (b = 0 ∨ b = c) := by
  by_cases h : a = 0
  · simp [duet,h,passes]
  simp only [duet,if_neg h,passes,common,bit,Bool.or_eq_true,beq_iff_eq,get_signal]
  constructor
  · rintro ⟨t,_,d,e⟩
    omega
  intro e
  exact ⟨c-1,⟨by omega,by omega⟩,by omega⟩

def duoRow (u : Nat) (home backup showAt : Fin n → Nat) : Row n where
  width := u
  test := fun i => duet u (home i) (backup i)
  send := fun i => signal u (showAt i)
  size := fun _ _ e => duet_size e
  fit := fun _ => length_lights

def firstLetter (h : Fin n → Name) := fun i => (h i).headD 0

def following (h : Fin n → Name) := fun i => (h i).tail

def dial (u : Nat) : Nat → (Fin n → Name) → (Fin n → Name) → (Fin n → Name) → List (Row n)
  | 0,_,_,_ => []
  | r+1,h,b,p => duoRow u (firstLetter h) (firstLetter b) (firstLetter p) ::
      dial u r (following h) (following b) (following p)

def One (u r : Nat) (x y : Name) :=
  possible (grid u r) x ∧ (y = x ∨ y ∈ peers u x)

theorem dial_price : widths (dial u r home backup showAt) = grid u r := by
  induction r generalizing home backup showAt
  · rfl
  rename_i r ih
  rw [dial,widths,List.map_cons,grid_succ]
  exact congrArg (List.cons u) ih

theorem One.valid (h : One u r x y) : possible (grid u r) y ∧ rank y = rank x := by
  obtain ⟨a,rfl|q⟩ := h
  · exact ⟨a,rfl⟩
  have t := peer a q
  exact ⟨t.1,t.2.1⟩

end Pinwheel.Collective.Subscription
