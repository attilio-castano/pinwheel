import Pinwheel.Collective.CoincidenceNecessary

/-! An OR of inner-product rectangles of minimum size partitions the accepted pairs. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}

variable {a b : Label → Int} {f g : Board}

theorem sums (h : ∀ x : Label, x.length = n → a x ≤ b x) (u : sum n b ≤ sum n a)
    (l : x.length = n) : a x = b x := by
  induction n generalizing a b x
  · simp at l
    subst x
    exact Int.le_antisymm (h [] rfl) u
  rename_i n ih
  have r (v : Bool) (w : Label) (t : w.length = n) : a (v::w) ≤ b (v::w) :=
    h _ (congrArg Nat.succ t)
  have p (v : Bool) := Rectangle.mono (r v)
  rw [sum,sum] at u
  cases x
  · simp at l
  rename_i v x
  apply ih (r v) _ (Nat.succ.inj l)
  have f := p false
  have t := p true
  cases v <;> omega

theorem cells (h : ∀ x y : Label, x.length = n → y.length = n → f x y ≤ g x y)
    (u : mass n whole g ≤ mass n whole f) (a : x.length = n) (b : y.length = n) :
    f x y = g x y := by
  have c (x : Label) (v : x.length = n) := Rectangle.mono (fun y d => h x y v d)
  have t := sums c u a
  exact sums (fun v p => h x v a p) (Int.le_of_eq t.symm) b

theorem packed (h : Correct n [l]) (c : l.length ≤ 2^n-1)
    (a : x.length = n) (b : y.length = n) :
    (l.countP fun r => r.holds x y) ≤ 1 := by
  have p : 0 < size n := Rectangle.positive
  have k : ((2^n : Nat) : Int) = size n := Int.natCast_pow _ _
  have t : (l.length : Int)+1 ≤ size n := by omega
  have w := Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt p)
  have e := Rectangle.upper (Rectangle.pure h)
  have f : mass n whole (Rectangle.plus matrix (Rectangle.times 2 (votes l))) ≤
      mass n whole Rectangle.ones := by
    rw [Rectangle.massPlus,Rectangle.massTimes,Rectangle.total,Rectangle.balance]
    grind
  have u : ∀ x y : Label, x.length = n → y.length = n →
      Rectangle.ones x y ≤ Rectangle.plus matrix (Rectangle.times 2 (votes l)) x y := by
    intro x y a b
    change 1 ≤ Rectangle.sign (dot x y) + 2*hits l x y
    rw [←Rectangle.single h a b]
    have g := Rectangle.positiveVotes (l:=l) (x:=x) (y:=y)
    have v : 0 ≤ hits l x y := Int.natCast_nonneg _
    cases z : active l x y <;> simp [z,Rectangle.sign] at g ⊢ <;> omega
  have z := cells u f a b
  change 1 = Rectangle.sign (dot x y) + 2*hits l x y at z
  cases s : dot x y <;> simp [Rectangle.sign,s,hits] at z <;> omega

end Pinwheel.Collective.Axes
