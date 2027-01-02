import Pinwheel.Collective.SensorDecode

/-! Check an edited program against both uploads and the observations
reported in script time. The START request is accepted at edge 90.
The loader, transport and Verilog runs are separate observations. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

structure Record where
  txIdle : Pins
  rxIdle : Pins
  tx : List (BitVec 64)
  rx : List (BitVec 64)
  sent : Nat
  count : Nat
  pulses : Nat
  samples : List Nat
  sender : Nat
  listener : Nat
  word : List Bool
  deriving DecidableEq

def Trial.record (q : Trial) : Record :=
  ⟨q.mode.chip.idle, q.reader.chip.idle, q.mode.image.words, q.reader.image.words,
    24, q.reader.count, pulses q.label,
    q.tests.map (90+·), 90+q.sendEnd, 90+q.readEnd, q.answer⟩

/-- Match the suffix against the four nominal signatures. Keep all
matches so that both a collision and an unknown word return no name. -/
def Plan.lookup (r : Plan) (word : List Bool) : List Label :=
  [Label.odd, .even, .b32, .a64].filter fun y =>
    word.drop r.ref.skip == (r.word y 0).drop r.ref.skip

def Names (r : Plan) (word : List Bool) : Option Label → Prop
  | some y => r.lookup word = [y]
  | none => ∀ y, r.lookup word ≠ [y]

def Checked (q : Trial) (rec : Record) (name : Option Label) :=
  q.record = rec ∧ Names q.reader rec.word name ∧
  ∀ s z : State 1, Free s → Free z →
  ∃ x, Attached s q.mode q.value q.ready x ∧
    ∀ y, Attached s q.mode q.value q.ready y →
      let tx := sender s q.mode y
      let rx := q.listenTo z (pin tx)
      Result tx (rec.sender-90) (bits q.value) ∧
      rises (pin tx) (rec.sender-90) = rec.pulses ∧
      (∀ t ≥ 1, (rx.state t).pins = {}) ∧
      rec.samples.map (fun t => raw rx (t-90)) = rec.word ∧
      Result rx (rec.listener-90) rec.word

theorem check {q : Trial} {rec : Record} {name : Option Label}
    (image : q.record = rec) (read : Names q.reader rec.word name) :
    Checked q rec name := by
  refine ⟨image,read,?_⟩
  subst rec
  intro s z a b
  refine ⟨_,a.loop q.mode q.value q.ready,?_⟩
  intro y peer
  have obs := q.observe a b peer
  simp only [Trial.record,Nat.add_sub_cancel_left,List.map_map,Function.comp_def]
  exact ⟨obs.data,obs.select _ (Nat.le_refl _),obs.passive,obs.captured,obs.reply⟩

end Pinwheel.Collective.Sensor
