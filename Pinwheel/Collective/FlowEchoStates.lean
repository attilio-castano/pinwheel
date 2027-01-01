import Pinwheel.Collective.FlowEcho

/-! All three states are necessary even with a clock and just an output
pulse to produce. True means open and unopposed in this stream model. -/
namespace Pinwheel.Collective.Flow.Silence

variable {α : Type} {x y : Hold}

def tail : Hold → List Bool → List Bool
  | _, [] => []
  | s, b::l => free s :: tail (helper s b) l

def afterTwo (a b : Bool) := helper (helper .late a) b

def CorrectAtTwo (enter : Bool → Bool → α) (finish : α → List Bool) :=
  ∀ a b, finish (enter a b) = tail (afterTwo a b) [true,true]

def histories : Hold → Bool × Bool
  | .late => (false,false)
  | .ready => (false,true)
  | .early => (true,false)

theorem separated (e : tail x [true,true] = tail y [true,true]) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem residuals : (∀ l, tail x l = tail y l) ↔ x = y := by
  exact ⟨fun h => separated (h _),by rintro rfl; simp⟩

theorem reachable (s : Hold) : afterTwo (histories s).1 (histories s).2 = s := by
  cases s <;> rfl

theorem enough : CorrectAtTwo afterTwo (fun z => tail z [true,true]) := by
  exact fun _ _ => rfl

theorem required {enter : Bool → Bool → α} {finish : α → List Bool}
    (h : CorrectAtTwo enter finish) :
    Function.Injective (fun s => enter (histories s).1 (histories s).2) := by
  intro p q e
  have z := congrArg finish e
  simp only [h _ _,reachable] at z
  exact separated z

theorem insufficient (enter : Bool → Bool → Bool) (finish : Bool → List Bool) :
    ¬CorrectAtTwo enter finish := by
  intro e
  let name := fun s => enter (histories s).1 (histories s).2
  have h : Function.Injective name := required e
  have a : name .early ≠ name .late := fun k => by have := h k; contradiction
  have b : name .ready ≠ name .late := fun k => by have := h k; contradiction
  have c : name .early ≠ name .ready := fun k => by have := h k; contradiction
  generalize name .ready = i at b c
  generalize name .early = j at a c
  generalize name .late = k at a b
  cases i <;> cases j <;> cases k <;> contradiction

end Pinwheel.Collective.Flow.Silence
