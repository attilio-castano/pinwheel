import Pinwheel.Collective.RectanglePlan

/-! Translate a rejecting sign to its opposite without changing its total energy. -/
namespace Pinwheel.Collective.Rectangle

variable {n m : Nat} {u v w : Label → Int} {x y : Label} {s t : Int}
variable {r q : Box} {f g h : Board}
variable {f' g' : Board} {a b : Int}
variable {l : List Box} {ls : List (List Box)}
variable {z : Label} {pred : Label → Bool}

def xor (z x : Label) := z.zipWith (· ^^ ·) x

def opposite (n : Nat) (pred : Label → Bool) (x : Label) :=
  ∀ y, y.length = n → pred y = true → dot x y = true

def Pure (n : Nat) (r : Box) :=
  ∀ x, x.length = n → r.a x = true → opposite n r.b x

theorem equalSum (h : ∀ x, x.length = n → u x = v x) : sum n u = sum n v := by
  exact Int.le_antisymm (mono fun x a => Int.le_of_eq (h x a))
    (mono fun x a => Int.le_of_eq (h x a).symm)

theorem translate (l : z.length = n) : sum n (fun x => u (xor z x)) = sum n u := by
  induction n generalizing z u
  · simp at l
    subst z
    rfl
  rename_i n ih
  cases z
  · simp at l
  rename_i b z
  have f := ih (u:=fun x => u (false::x)) (Nat.succ.inj l)
  have g := ih (u:=fun x => u (true::x)) (Nat.succ.inj l)
  rw [sum,sum]
  unfold xor at f g ⊢
  cases b <;> simp [f,g,Int.add_comm]

theorem linear (h : x.length = z.length) :
    dot (xor z x) y = (dot z y ^^ dot x y) := by
  induction z generalizing x y
  · simp at h
    subst x
    simp [xor,dot]
  rename_i c z ih
  cases x
  · simp at h
  cases y
  · simp [dot]
  rename_i b x a y
  change dot ((c ^^ b)::xor z x) (a::y) = _
  rw [dot,dot,dot,ih (Nat.succ.inj h)]
  cases a <;> cases b <;> cases c <;> simp <;> grind

theorem countNonneg : 0 ≤ sum n (bit pred) := by
  rw [←squareBit]
  exact energy

theorem noOpposite (u : ¬∃ x, x.length = n ∧ pred x = true) : sum n (bit pred) = 0 := by
  have h : sum n (bit pred) = sum n (fun _ => 0) := by
    apply equalSum
    intro x a
    have v : pred x = false := Bool.eq_false_iff.mpr fun p => u ⟨_,a,p⟩
    simp [bit,v]
  rw [h,constant,Int.mul_zero]

end Pinwheel.Collective.Rectangle
