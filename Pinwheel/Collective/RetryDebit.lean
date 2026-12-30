import Pinwheel.Collective.RetryOffers

/-! Lose one match at a chosen input on L, with an optional
independently chosen loss on H. Both alternatives leave every
phase where it started. -/
namespace Pinwheel.Collective.Retry

open Cycle (off on)
open Transform (exchange inverse)
open Feedback (Below)

def debit (i : Fin k) : Price k := fun q => if q = i then -1 else 0

variable {k : Nat} (hk : 3 ≤ k)

def last : Fin k := ⟨k-1,by omega⟩

def next : Map k := fun q => ⟨run k q.val [false], (rotates hk).inside _ q.isLt⟩

def back : Map k := fun q => ⟨run k q.val (off (k-1)), (repeat_R hk _).inside _ q.isLt⟩

theorem reverse_step (i : Fin k) : back hk (next hk i) = i := by
  apply Fin.ext
  change run k (run k i.val [false]) (off (k-1)) = i.val
  rw [← join,show [false] ++ off (k-1) = off k by
    simp only [off,List.cons_append,List.nil_append,← List.replicate_succ]
    rw [Nat.sub_add_cancel (by omega)]]
  exact (rotation hk _ i.isLt).1

theorem debit_last : Pays (off (k+1)) k (next hk) (debit (last hk)) := by
  intro i
  rw [show off (k+1) = off k ++ [false] by rw [off,off,List.replicate_succ']]
  rw [sum,join,(rotation hk _ i.isLt).1,(rotation hk _ i.isLt).2]
  refine ⟨rfl,?_⟩
  simp [cost,fee,debit,last,Fin.ext_iff]
  split <;> split <;> omega

include hk in
theorem full_lap : Pays (on (k+1)) k id (free : Price k) := by
  intro i
  have p := pass_lap hk (Nat.le_of_lt i.isLt)
  exact ⟨p.1,by simp [p.2,free]⟩

theorem endpoints (n : Nat) : Below (off n) (on n) := by
  induction n
  · exact Below.same []
  rename_i n ih
  have ok : Below [false] [true] := ⟨rfl,rfl⟩
  simpa [on,off,List.replicate_succ] using ok.seq ih

theorem debit_both :
    Offers id id (debit (last hk)) (debit (last hk)) := by
  have a : Offers (next hk) (next hk) (debit (last hk)) (debit (last hk)) :=
    ⟨_,_,_,Below.same _,debit_last hk,debit_last hk⟩
  have inv : back hk ∘ next hk = id := funext (reverse_step hk)
  simpa [inv,free] using a.seq (plain hk (back hk) (back hk))

theorem debit_left : Offers id id (debit (last hk)) free := by
  have a : Offers (next hk) id (debit (last hk)) free :=
    ⟨_,_,_,endpoints _,debit_last hk,full_lap hk⟩
  have inv : back hk ∘ next hk = id := funext (reverse_step hk)
  have s := a.seq (plain hk (back hk) id)
  rw [inv] at s
  exact s.change (fun _ => Int.add_zero _) (fun _ => Int.add_zero _)

theorem rename_prices {x y : Price k} (p : Offers id id x y) (i j : Fin k) :
    Offers id id (x ∘ exchange i (last hk)) (y ∘ exchange j (last hk)) := by
  have a := plain hk (exchange i (last hk)) (exchange j (last hk))
  have inv (q : Fin k) : exchange q (last hk) ∘ exchange q (last hk) = id := funext (inverse _ _)
  simpa [free,inv,Function.comp_def] using (a.seq p).seq a

theorem at_point (i : Fin k) : debit (last hk) ∘ exchange i (last hk) = debit i := by
  funext q
  simp [debit,exchange]
  grind

include hk in
theorem assigned (i j : Fin k) : Offers id id (debit i) (debit j) := by
  simpa only [at_point] using rename_prices hk (debit_both hk) i j

include hk in
theorem alone (i : Fin k) : Offers id id (debit i) free := by
  have m := rename_prices hk (debit_left hk) i i
  rw [at_point] at m
  exact m

end Pinwheel.Collective.Retry
