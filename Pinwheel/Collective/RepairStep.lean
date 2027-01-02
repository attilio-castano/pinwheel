import Pinwheel.Collective.CadenceRepair

/-! Read the current loss directly at the end of any word and update on the next grant. -/
namespace Pinwheel.Collective.Repair

open Cycle Stages Cadence

variable {k d g L x y z A B J a b i j m n r α β : Nat} {u w v : List Bool}

def step (k v a : Nat) := if k ∣ v+a then a else a+1

theorem volume (w : List Bool) : w.length = w.count true + w.count false := by
  induction w
  · rfl
  rename_i c w ih
  cases c <;> simp <;> omega

theorem cycles (pos : 0 < k) (w : List Bool) :
    k * hits k 0 w = w.count true + loss k w + act k w 0 := by
  have := balance pos w
  have := volume w
  have := used pos w
  unfold loss
  omega

theorem aligned (pos : 0 < k) (w : List Bool) :
    act k w 0 = 0 ↔ k ∣ w.count true + loss k w := by
  have h : k ∣ w.count true + loss k w + act k w 0 := ⟨_,(cycles pos w).symm⟩
  constructor
  · intro eq
    simpa [eq] using h
  intro div
  exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right div).mpr h) (Cycle.closed w pos)

theorem reject (pos : 0 < k) (u : List Bool) (n : Nat) :
    loss k (u++on n) = loss k u := by
  have := bound (Cycle.closed u pos) (on n)
  rw [loss,Stages.split pos,List.count_append]
  simp [on,List.count_replicate] at this ⊢
  rw [this,Nat.add_zero]
  rfl

theorem freeSlots (valid : i < k) (n : Nat) : served k i (off n) = n-i := by
  have h := Blocks.quiet (w := off n) (q := i) k (fun _ _ _ => by simp [off,List.getElem?_replicate])
  have eq := balance valid (off n)
  simp [h.1,Cycle.wait,show (off n).length = n by simp [off]] at eq
  omega

theorem grant (pos : 0 < k) (u : List Bool) (n : Nat) :
    loss k (u++off n) = loss k u + min n (act k u 0) := by
  have le := used pos u
  rw [loss,loss,Stages.split pos,List.count_append,freeSlots (Cycle.closed u pos)]
  have cnt : (off n).count false = n := by simp [off]
  rw [cnt]
  omega

theorem update (pos : 0 < k) (w : List Bool) :
    loss k (w++[false]) = step k (w.count true) (loss k w) := by
  change loss k (w++off 1) = _
  simp only [grant pos,step,← aligned pos]
  split <;> omega

theorem move (k v a : Nat) : a ≤ step k v a ∧ step k v a ≤ a+1 := by
  unfold step
  split <;> omega

theorem unchanged : step k n a = a ↔ k ∣ n+a := by
  unfold step
  split <;> simp_all

theorem invariant {P : Nat → Nat → Nat → Prop} (one : 0 < k) (two : 0 < d) (both : 0 < L)
    (start : P 0 0 0) (advance : ∀ n A B J, P A B J → P (step k n A) (step d n B) (step L n J))
    (w : List Bool) : P (loss k w) (loss d w) (loss L w) := by
  suffices ∀ v : List Bool, P (loss k v.reverse) (loss d v.reverse) (loss L v.reverse) by
    simpa using this w.reverse
  intro v
  induction v
  · exact start
  rename_i c v ih
  rw [List.reverse_cons]
  cases c
  · rw [update one,update two,update both]
    exact advance _ _ _ _ ih
  change P (loss k (v.reverse++on 1)) (loss d (v.reverse++on 1)) (loss L (v.reverse++on 1))
  rwa [reject one,reject two,reject both]

end Pinwheel.Collective.Repair
