import Pinwheel.Collective.RectangleShift

/-! Each all-one rectangle occupies at most half a row of the full table. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}
variable {z : Label} {pred : Label → Bool}

theorem negative (h : opposite n pred x) : walsh n (bit pred) x = (-1)*sum n (bit pred) := by
  rw [walsh,←left]
  apply equalSum
  intro y a
  cases b : pred y
  · simp [bit,b]
  · rw [matrix,h y a b]
    rfl

theorem shifted (h : opposite n pred z) (l : x.length = z.length) :
    walsh n (bit pred) (xor z x) = (-1)*walsh n (bit pred) x := by
  rw [walsh,walsh,←left]
  apply equalSum
  intro y a
  cases b : pred y
  · simp [bit,b]
  · rw [matrix,linear l,h y a b,signMul,Int.mul_assoc]
    rfl

theorem contribution {a b : Bool} (s t : Int) (p : a = true → t = -1*s)
    (q : b = true → -1*t = -1*s) :
    ((if a then 1 else 0) + (if b then 1 else 0))*(s*s) ≤ t*t := by
  have u := Int.sq_nonneg t
  cases a <;> cases b <;> simp at p q ⊢
  · grind
  · simp [q]
  · rw [p,Int.neg_mul_neg]
    exact Int.le_refl _
  · have a : s = 0 := by omega
    simp [q,a]

theorem reflect (h : Pure n r) (l : z.length = n) (a : r.a z = true)
    (b : x.length = n) :
    (bit r.a x + bit r.a (xor z x)) * (sum n (bit r.b) * sum n (bit r.b)) ≤
      square (walsh n (bit r.b)) x := by
  apply contribution
  · exact fun u => negative (h x b u)
  · intro w
    rw [←shifted (h z l a) (b.trans l.symm)]
    exact negative (h _ (by simp [xor,b,l]) w)

theorem ticket (h : Pure n r) (l : z.length = n) (a : r.a z = true) :
    (sum n (bit r.a) + sum n (bit r.a))*(sum n (bit r.b) * sum n (bit r.b)) ≤
      size n * sum n (bit r.b) := by
  have v := mono (n:=n) (fun x b => reflect (x:=x) h l a b)
  rw [right,add,translate l,parseval,squareBit] at v
  exact v

theorem maximum (h : Pure n r) : 2*mass n r ones ≤ size n := by
  rw [area]
  have u : 0 ≤ size n := Int.le_of_lt positive
  by_cases x : ∃ z, z.length = n ∧ r.a z = true
  · obtain ⟨z,l,v⟩ := x
    have w := countNonneg (pred:=r.b) (n:=n)
    rcases (show 0 = sum n (bit r.b) ∨ 0 < sum n (bit r.b) by omega) with a|a
    · simpa [←a] using u
    · have b := ticket h l v
      apply Int.le_of_mul_le_mul_right _ a
      grind
  · simpa [noOpposite x] using u

end Pinwheel.Collective.Rectangle
