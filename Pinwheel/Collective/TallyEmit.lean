import Pinwheel.Collective.TallyPool

/-! The shared predicate at each of the four clocks, including the released boundary. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {I : Type} {w : List Mask} {xs : List Slot} {x : Slot} {votes : I → Slot}
variable {lists : I → List Slot} {u v : List Bool} {a b : I → List Bool} {i j : Nat}

def emit (u : List Bool) := u.flatMap fun b => [b,b,b,false]

theorem emitWidth (u : List Bool) : (emit u).length = 4*u.length := by
  induction u
  · simp [emit]
  rename_i head u ih
  rw [show emit (head :: u) = [head,head,head,false] ++ emit u from rfl,
    List.length_append,ih,List.length_cons (a := head) (as := u),Nat.mul_succ]
  exact Nat.add_comm ..

theorem emitOne (u : List Bool) : emit (u ++ [false]) = waveform u := by
  induction u
  · rfl
  rename_i b u ih
  unfold emit at ih ⊢
  rw [List.cons_append,List.flatMap_cons,ih]
  rfl

theorem rawOf (w : List Mask) (xs : List Slot) : emit (payload w xs) = scan w xs := by
  induction xs
  · rfl
  rename_i x xs ih
  unfold emit payload scan at *
  rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,ih]
  exact congrArg (· ++ _) (emitOne _)

theorem emitGet (u : List Bool) (hj : j < u.length) (hi : i < 4) :
    (emit u)[4*j+i]? = some (u[j] && decide (i < 3)) := by
  induction u generalizing j
  · simp at hj
  rename_i b u ih
  cases j
  · have lt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases lt with rfl|rfl|rfl|rfl <;> cases b <;> rfl
  rename_i j
  rw [show emit (b :: u) = [b,b,b,false] ++ emit u from rfl,List.getElem?_append,
    if_neg (by simp; omega),show 4*(j+1)+i-[b,b,b,false].length = 4*j+i by simp; omega]
  exact ih (by simpa using hj : j < _)

theorem Overlay.emitAll (l : Overlay u a) :
    Overlay (emit u) (fun m => emit (a m)) := by
  induction l
  · exact .nil
  rename_i bits _ ih
  exact .cons bits (.cons bits (.cons bits (.cons (bits := fun _ => false) (by simp) ih)))

end Pinwheel.Collective.Tally
