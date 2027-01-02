import Pinwheel.Collective.Fuel

/-! The two observers count all active symbols and every other one in a run. -/
namespace Pinwheel.Collective.Tally

variable {a b : Bool} {w v : List Bool} {α : Type} {u : List α} {f g : α → Bool}

def C (w : List Bool) : Int := w.count true

def Y : List Bool → Int
  | [] => 0
  | [true] => 1
  | true :: _ :: w => 1 + Y w
  | false :: w => Y w

def X (w : List Bool) : Int := C w - Y w

@[simp] theorem falseC : C (false::w) = C w := by
  simp [C]

@[simp] theorem trueC : C (true::w) = C w + 1 := by
  simp [C]

@[simp] theorem falseY : Y (false::w) = Y w := by
  rfl

theorem trueY : Y (true::w) = 1+Y w.tail := by
  cases w <;> rfl

@[simp] theorem falseX : X (false::w) = X w := by
  simp [X]

@[simp] theorem trueX : X (true::a::w) = X w + a.toNat := by
  cases a <;> simp [X,trueY] <;> omega

theorem increments (w : List Bool) : Y w.tail ≤ Y w ∧ Y w ≤ Y w.tail+1 := by
  induction w
  · exact ⟨Int.le_refl _,by decide⟩
  rename_i b w ih
  cases b <;> simp [trueY] <;> omega

theorem within (w : List Bool) : 0 ≤ X w ∧ X w ≤ Y w ∧ 2*Y w ≤ w.length+1 := by
  induction w using Y.induct
  · decide
  · decide
  · rename_i b w ih
    cases b <;> simp [trueY] <;> omega
  simp
  omega

theorem gap (w : List Bool) : Y w ≤ X w + Y (w.map (!·)).tail + 1 := by
  induction w using Y.induct
  · decide
  · decide
  · rename_i b w ih
    have p := increments (w.map (!·))
    cases b <;> simp [trueY] <;> omega
  rename_i w ih
  have p := increments (w.map (!·))
  simp
  omega

theorem blank (w : List Bool) : C w + C (w.map (!·)) = w.length := by
  induction w
  · rfl
  rename_i b w ih
  cases b <;> simp <;> omega

theorem turnOn (w : List Bool) : X w ≤ X (true::w) ∧ Y w ≤ Y (true::w) := by
  have := increments w
  simp only [X,trueC,trueY]
  omega

end Pinwheel.Collective.Tally
