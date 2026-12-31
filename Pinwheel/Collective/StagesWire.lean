import Pinwheel.Collective.StagesRow

/-! The single mandatory hit buys a short drain. Without it a miss certifies success. -/
namespace Pinwheel.Collective.Stages

open Cycle Blocks

variable {k q r i j m n : Nat} {u w : List Bool} {ws : List (List Bool)} {b : Bool}

def width (b : Bool) (k : Nat) := k + b.toNat

def row (b : Bool) (w : List Bool) := w ++ if b then [true] else []

def wire (b : Bool) (ws : List (List Bool)) := ws.flatMap (row b)

theorem row_length (b : Bool) (w : List Bool) :
    (row b w).length = width b w.length := by
  cases b <;> simp [row,width]

theorem wire_cons (b : Bool) (w : List Bool) (ws : List (List Bool)) :
    wire b (w::ws) = row b w ++ wire b ws := by
  rfl

theorem Uniform.length (grid : Uniform k ws) (b : Bool) :
    (wire b ws).length = width b k * ws.length := by
  induction ws
  · simp [wire]
  rename_i w ws ih
  rw [wire_cons,List.length_append,row_length,grid.head,ih grid.tail,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem pay (sz : w.length = k) (lo : q ≤ k) (inside : advance w q < width b k) :
    hits (width b k) q (row b w) = 1 ∧ act (width b k) (row b w) q = advance w q := by
  have a := cap (w := w) (q := q) (by omega)
  have first : First (row b w) q (advance w q) := by
    refine ⟨next w q,?_,?_⟩
    · rcases Nat.lt_or_eq_of_le a with lt|eq
      · rw [row,List.getElem?_append_left lt,blocked lt]
      cases b
      · simp [width] at inside
        omega
      simp [row,eq]
    intro i x y
    rw [row,List.getElem?_append_left (by omega),free x y]
    simp
  have eq : (row b w).length = width b k := by rw [row_length,sz]
  have := first.pay (Nat.le_of_eq eq)
  rw [eq,Nat.add_sub_cancel_left] at this
  exact this

theorem miss (sz : w.length = k) (lo : q ≤ k) (endAt : k ≤ advance w q) :
    hits k q (row false w) = 0 ∧ act k (row false w) q = 0 := by
  simp only [row,Bool.false_eq_true,↓reduceIte,List.append_nil]
  have quiet' := quiet (w := w) (q := q) k (fun i l h => by rw [free l (by omega)]; simp)
  rw [sz,Nat.sub_eq_zero_of_le lo] at quiet'
  exact quiet'

end Pinwheel.Collective.Stages
