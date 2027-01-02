import Pinwheel.Collective.SensorMargin

/-! Check a program edit, the claimed decoding range and an
explicit collision at the first failing bound. Both transfers must
finish before or at the scheduled read. -/
namespace Pinwheel.Collective.Sensor

def unpack : List Bool → Option Label
  | [false,false,false] => some .odd
  | [true,false,false] => some .even
  | [true,true,false] => some .b32
  | [true,true,true] => some .a64
  | _ => none

def Margin.failure : Margin → Option Nat
  | .blind => some 0
  | .nominal => some 1
  | .one => some 2
  | .aligned => none

structure Collision where
  a : Label
  i : Nat
  b : Label
  j : Nat
  word : List Bool

abbrev Boundary (r : Plan) (m : Margin) (w : Option Collision) : Prop :=
  match w with
  | none => m.failure = none
  | some c => m.failure = some (max c.i c.j) ∧ c.a ≠ c.b ∧
      r.word c.a c.i = c.word ∧ r.word c.b c.j = c.word

instance (r : Plan) (m : Margin) (w : Option Collision) : Decidable (Boundary r m w) := by
  cases w <;> unfold Boundary <;> infer_instance

structure Rating where
  margin : Margin
  key : List Bool
  answer : Option Label
  boundary : Option Collision

abbrev Binds (q : Trial) (rec : Record) (a : Rating) :=
  q.reader.margin = a.margin ∧ q.reader.readCode rec.word = a.key ∧ unpack a.key = a.answer ∧
    rec.sender ≤ 1240 ∧ rec.listener ≤ 1240

structure Rated (q : Trial) (rec : Record) (name : Option Label) (a : Rating) : Prop where
  execution : Checked q rec name
  edit : Binds q rec a
  failure : Boundary q.reader a.margin a.boundary
  exactRange : ∀ d, a.margin.covers d ↔ q.reader.Resolves d
  recovers : ∀ d, a.margin.covers d ↔ q.reader.Correct d
  covered : a.margin.covers q.extra → a.answer = some q.label

theorem rate {q : Trial} {rec : Record} {lookup : Option Label} {a : Rating}
    (run : Checked q rec lookup) (edit : Binds q rec a)
    (failure : Boundary q.reader a.margin a.boundary) :
    Rated q rec lookup a := by
  have name := edit.1
  refine ⟨run,edit,failure,fun d => ?_,fun d => ?_,?_⟩
  · rw [← name,Plan.best]
  · rw [← name,Plan.rating]
  rw [← name,Plan.rating]
  intro yes
  have recovers : q.reader.readCode rec.word = code q.label := by
    rw [← run.1]
    exact yes _ _ (Nat.le_refl _)
  rw [← edit.2.2.1,← edit.2.1,recovers]
  cases q.label <;> rfl

instance (m : Margin) (d : Nat) : Decidable (m.covers d) := by
  cases m <;> unfold Margin.covers <;> infer_instance

end Pinwheel.Collective.Sensor
