import Pinwheel.Collective.RoundsPartial
import Pinwheel.Collective.Compatibility

/-! Count the possible sequences of partial observations, one radix digit per bus position. -/
namespace Pinwheel.Collective.Rounds

variable {m q n r t i j k v b : Nat}
variable {p u w s : Nat} {x y : Row} {a a' : Offers}

def pack (p : Nat) : (b : Nat) → (Fin b → Fin (p+1)) → Nat
  | 0, _ => 0
  | b+1, f => (p+1)*pack p b (fun i => f i.succ) + (f 0).val

theorem packed (p b : Nat) (f : Fin b → Fin (p+1)) : pack p b f < (p+1)^b := by
  induction b
  · simp [pack]
  rename_i b ih
  rw [pack,Nat.pow_succ,Nat.mul_comm _ (p+1)]
  have cap := Nat.mul_le_mul_left (p+1) (ih (fun i => f i.succ))
  change (p+1)*(pack p b (fun i => f i.succ) + 1) ≤ _ at cap
  rw [Nat.mul_succ] at cap
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f 0).isLt _) cap

theorem separate (p b : Nat) : Function.Injective (pack p b) := by
  induction b
  · intro f g _
    funext i
    exact Fin.elim0 i
  rename_i b ih
  intro f g eq
  rw [pack,pack] at eq
  have h := congrArg (· % (p+1)) eq
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (f 0).isLt,Nat.mod_eq_of_lt (g 0).isLt] at h
  rw [h] at eq
  have tail := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ p) (Nat.add_right_cancel eq)
  funext i
  cases i using Fin.cases
  · exact Fin.ext h
  rename_i j
  exact congrFun (ih tail) j

theorem bitCost (F : Fin t → Fin b → Fin (p+1)) (inj : Function.Injective F) :
    t ≤ (p+1)^b := by
  let rank (i : Fin t) : Fin ((p+1)^b) := ⟨pack _ _ (F i),packed _ _ _⟩
  have keep : Function.Injective rank :=
    fun _ _ eq => inj (separate _ _ (congrArg Fin.val eq))
  have distinct : ((List.finRange t).map rank).Nodup := List.Pairwise.map rank
    (fun _ _ ne eq => ne (keep eq)) (List.nodup_finRange t)
  have h := List.Nodup.length_le_of_subset (l₂ := List.finRange ((p+1)^b))
    distinct (fun d _ => List.mem_finRange d)
  simpa using h

end Pinwheel.Collective.Rounds
