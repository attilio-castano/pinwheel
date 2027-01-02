import Pinwheel.Collective.SensorAcquire

/-! One-way fanout from the clock of a sensor circuit. The only data
link to the second machine is a delayed copy of its clock pin. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

structure Trial where
  mode : Mode
  value : BitVec 24
  reader : Plan
  ready : Nat
  lag : Nat := 0
  extra : Nat := 0

namespace Trial

variable (q : Trial)

def label := q.mode.label q.value
def rise := q.ready + 4 + q.lag
def sendEnd := q.ready + 244 + width q.label
def readEnd := q.reader.stop q.rise q.extra
def answer := q.reader.word q.label q.extra
def origin := q.reader.origin q.rise q.extra
def tests := q.reader.ask.map (fun t => q.origin+t)

def listenTo (z : State b) (clock : Wire) :=
  live z q.reader.chip q.reader.count (cable clock q.lag (q.ready+242) q.extra)

variable {a b : Nat} {s : State a} {z : State b} {x : Wire}

structure Observations (tx : Device a q.mode.chip) (rx : Device b q.reader.chip) : Prop where
  data : Result tx q.sendEnd (bits q.value)
  select : ∀ t ≥ q.sendEnd, rises (pin tx) t = pulses q.label
  passive : ∀ t ≥ 1, (rx.state t).pins = {}
  captured : q.tests.map (raw rx) = q.answer
  reply : Result rx q.readEnd q.answer

theorem link (ok : Free z) :
    Mounted (q.listenTo z (sck q.label q.ready)) q.label q.rise q.extra := by
  constructor
  · exact ok.start _ _ (by have := q.reader.size.2; omega)
  funext t
  rw [listenTo,live_input,tap]
  rfl

theorem observe (tx : Free s) (rx : Free z) (wired : Attached s q.mode q.value q.ready x) :
    q.Observations (sender s q.mode x) (q.listenTo z (pin (sender s q.mode x))) := by
  obtain ⟨eq,data⟩ := transmit tx wired
  rw [eq]
  have tap0 := q.link rx
  refine ⟨data,?_,fun t lo => tap0.passive lo,?_,tap0.read⟩
  · intro t late
    rw [eq]
    exact selected late
  change q.tests.map (raw (q.listenTo z (sck q.label q.ready))) = q.answer
  rw [tap0.signal,tests,List.map_map]
  exact q.reader.code _ _ _

theorem solve (tx : Free s) (rx : Free z) :
    ∃ x, Attached s q.mode q.value q.ready x ∧
      q.Observations (sender s q.mode x) (q.listenTo z (pin (sender s q.mode x))) ∧
      ∀ y, Attached s q.mode q.value q.ready y → y = x := by
  have attached := tx.loop q.mode q.value q.ready
  exact ⟨_,attached,q.observe tx rx attached,fun _ h => h.unique attached⟩

theorem readTime :
    q.readEnd = q.ready+249+q.lag+(if q.reader.ref = .edge then q.extra else 0)
      +q.reader.stride*q.reader.samples := by
  rw [readEnd,Plan.haltAt,rise]
  omega

theorem deadlines (ready : q.ready ≤ 750) (wire : q.lag ≤ 32)
    (cost : (if q.reader.ref = .edge then q.extra else 0)+q.reader.stride*q.reader.samples ≤ 94) :
    q.sendEnd ≤ 1021 ∧ q.readEnd ≤ 1125 := by
  have le : width q.label ≤ 27 := by cases q.label <;> decide
  rw [sendEnd,readTime]
  omega

theorem preset (ready : q.ready ≤ 750) (wire : q.lag ≤ 32) (shift : q.extra ≤ 64)
    (r : Reader) (plan : q.reader = r.plan) : q.sendEnd ≤ 1021 ∧ q.readEnd ≤ 1125 := by
  apply q.deadlines ready wire
  rw [plan]
  cases r <;> simp [Reader.plan,Plan.three,Plan.early,Plan.wait,Plan.full,Plan.four] <;> omega

end Trial

end Pinwheel.Collective.Sensor
