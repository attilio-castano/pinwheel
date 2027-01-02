import Pinwheel.Collective.StagesScore

/-! An arbitrary subsequence may skip even the first open slot of the desired type. -/
namespace Pinwheel.Collective.Stages

open Cycle

variable {k d q r i j m n : Nat} {u w : List Bool} {b : Bool} {f : Nat → Nat}

structure Serving (w : List Bool) (k q n : Nat) (f : Nat → Nat) : Prop where
  free : ∀ i, i < n → w[f i]? = some false
  label : ∀ i, i < n → f i % k = (q+i) % k
  order : ∀ i j, i < j → j < n → f i < f j

def Can (w : List Bool) (k q n : Nat) := ∃ f, Serving w k q n f

def rotate (k q : Nat) := if q = 0 then k-1 else q-1

theorem shifted (eq : i%k = j%k) (d : Nat) : (i+d)%k = (j+d)%k := by
  rw [← Nat.mod_add_mod i,eq,Nat.mod_add_mod]

theorem unshift (pos : 0 < k) : (i+1)%k = (j+1)%k ↔ i%k = j%k := by
  refine ⟨fun eq => ?_,fun eq => shifted eq _⟩
  have := shifted eq (k-1)
  rwa [Nat.add_assoc,Nat.add_assoc,show 1+(k-1) = k by omega,Nat.add_mod_right,Nat.add_mod_right] at this

theorem spin (valid : q < k) (i : Nat) : (rotate k q+i+1)%k = (q+i)%k := by
  rw [Nat.add_right_comm]
  unfold rotate
  split
  · rename_i z
    rw [z,show k-1+1 = k by omega,Nat.add_mod_left,Nat.zero_add]
  rw [show q-1+1 = q by omega]

theorem Serving.later (s : Serving (b::w) k q n f) (valid : q < k)
    (skip : q ≠ 0 ∨ b = true) (hi : i < n) : 0 < f i := by
  suffices 0 < f 0 by
    rcases Nat.eq_zero_or_pos i with eq|gt
    · exact eq ▸ this
    exact Nat.lt_trans this (s.order 0 i gt hi)
  have a := s.free 0 (by omega)
  have c := s.label 0 (by omega)
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq] at a c
  have e : b = false := Option.some.inj a
  rw [Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt valid] at c
  rcases skip with ne|z
  · exact ne c.symm
  simp [e] at z

theorem Can.skip (valid : q < k) (skip : q ≠ 0 ∨ b = true) :
    Can (b::w) k q n ↔ Can w k (rotate k q) n := by
  constructor
  · rintro ⟨g,h⟩
    have step (i : Nat) (hi : i < n) : g i-1+1 = g i := by
      have := h.later valid skip hi
      omega
    refine ⟨fun i => g i-1,?_,?_,?_⟩
    · intro i hi
      change (b::w)[g i-1+1]? = some false
      rw [step i hi,h.free _ hi]
    · intro i hi
      rw [← unshift (by omega),step i hi,h.label _ hi,spin valid]
    intro i j lt hi
    have := h.order _ _ lt hi
    have := step i (by omega)
    omega
  rintro ⟨g,h⟩
  refine ⟨fun i => g i+1,h.free,?_,fun i j a b => Nat.succ_lt_succ (h.order i j a b)⟩
  intro i hi
  rw [← spin valid,unshift (by omega)]
  exact h.label _ hi

theorem Can.nil (k q : Nat) (w : List Bool) : Can w k q 0 := by
  exact ⟨id,⟨fun i hi => by omega,fun i hi => by omega,fun i j _ hi => by omega⟩⟩

theorem Can.take (pos : 0 < k) : Can (false::w) k 0 (n+1) ↔ Can w k 0 n := by
  constructor
  · rintro ⟨g,h⟩
    have step (i : Nat) (hi : i < n) : g (i+1)-1+1 = g (i+1) := by
      have := h.order 0 (i+1) (by omega) (by omega)
      omega
    refine ⟨fun i => g (i+1)-1,?_,?_,?_⟩
    · intro i hi
      change (false::w)[g (i+1)-1+1]? = some false
      rw [step _ hi,h.free _ (by omega)]
    · intro i hi
      rw [Nat.zero_add,← unshift pos,step i hi,h.label _ (by omega),Nat.zero_add]
    intro i j lt hi
    have := h.order (i+1) (j+1) (by omega) (by omega)
    have := step i (by omega)
    omega
  rintro ⟨g,h⟩
  refine ⟨fun i => Nat.casesOn i 0 (fun j => g j+1),?_,?_,?_⟩
  · rintro (_|i) hi
    · rfl
    exact h.free _ (by omega)
  · rintro (_|i) hi
    · rfl
    exact shifted (h.label i (by omega)) 1
  rintro (_|i) (_|j) lt hi
  · omega
  · exact Nat.succ_pos _
  · omega
  exact Nat.succ_lt_succ (h.order i j (by omega) (by omega))

end Pinwheel.Collective.Stages
