import Pinwheel.Collective.RadixClocks

/-! The action on every live subset is determined by two-party experiments. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}
  {zs : List (ι → Bool)} {j : ι}

def Same (xs ys : Contest ι) :=
  ∀ i j, score xs i ≤ score xs j ↔ score ys i ≤ score ys j

def Winners (xs ys : Contest ι) :=
  ∀ g s, Active g s → ∀ i ∈ g, Live (run g s xs).finish i ↔ Live (run g s ys).finish i

theorem wins (h : Active g s) (hi : i ∈ g) :
    Live (run g s xs).finish i ↔
      Live s i ∧ ∀ j ∈ g, Live s j → score xs j ≤ score xs i := by
  rw [tied h hi]
  apply and_congr_right
  intro a
  constructor
  · intro e j hj b
    rw [e]
    exact upper h hj b
  · intro greatest
    obtain ⟨j,hj,b,e⟩ := attained h xs
    exact Nat.le_antisymm (upper h hi a) (e ▸ greatest j hj b)

theorem duel (xs : Contest ι) (i j : ι) :
    Live (run [i,j] initial xs).finish j ↔ score xs i ≤ score xs j := by
  rw [wins (g:=[i,j]) (s:=initial) (i:=j) ⟨i,by simp,rfl⟩ (by simp)]
  simp [initial,Live,muted]

theorem classify : Winners xs ys ↔ Same xs ys := by
  constructor
  · intro h i j
    rw [← duel,← duel]
    exact h [i,j] initial ⟨i,by simp,rfl⟩ j (by simp)
  · intro h g s z i hi
    rw [wins z hi,wins z hi]
    unfold Same at h
    simp only [h]

theorem range (xs : Contest ι) (i : ι) : score xs i < 2^xs.length := by
  simpa [score,read] using fits (read xs i)

theorem join_score (xs ys : Contest ι) (i : ι) :
    score (xs ++ ys) i = score xs i * 2^ys.length + score ys i := by
  induction xs
  · simp [score,read,value]
  rename_i o xs ih
  rw [List.cons_append,score_cons,score_cons,ih,List.length_append,Nat.pow_add,Nat.add_mul]
  simp [Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem between {l m : Nat} (hx : x < y) (small : l < n) :
    x*n+l < y*n+m := by
  have e := Nat.mul_le_mul_right n hx
  rw [Nat.succ_mul] at e
  omega

theorem product (xs ys : Contest ι) (i j : ι) :
    score (xs ++ ys) i ≤ score (xs ++ ys) j ↔
      score xs i < score xs j ∨ score xs i = score xs j ∧ score ys i ≤ score ys j := by
  rw [join_score,join_score]
  rcases Nat.lt_trichotomy (score xs i) (score xs j) with h|h|h
  · exact iff_of_true (Nat.le_of_lt (between h (range ys i))) (.inl h)
  · simp [h]
  · have e := between (m:=score ys i) h (range ys j)
    omega

theorem square (xs : Contest ι) : Winners (xs++xs) xs := by
  rw [classify]
  intro i j
  rw [product]
  omega

theorem regular (xs ys : Contest ι) : Winners (xs++ys++xs) (xs++ys) := by
  rw [classify]
  intro i j
  rw [product]
  have x := product xs ys i j
  have y := product xs ys j i
  omega

theorem substitute {ws : Contest ι} (h : Winners xs ys) (e : Winners zs ws) :
    Winners (xs++zs) (ys++ws) := by
  rw [classify] at h e ⊢
  intro i j
  rw [product,product]
  have a := h i j
  have b := h j i
  have c := e i j
  omega

end Pinwheel.Collective.Radix
