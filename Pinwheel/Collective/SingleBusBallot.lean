import Pinwheel.Collective.SingleBusLayout
import Pinwheel.Collective.ReplayEvolution
import Pinwheel.Collective.SevenEchoClosed

/-! The resident ballot on the two-wire board. Arbitrary tap orders,
independent delays and arbitrary initial free states with tag credit.
The only restriction on the fault's effective contributions is at
the first sample. Times are relative to START acceptance. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady Seven Seven.Echo

/-- A fault is a substituted contribution to the bank, after propagation.
Every observer sees the same substitution on tick 6. Contributions may
vary arbitrarily by receiver and time on all other clocks. -/
structure BallotRun where
  delay : Board
  order : Port → Bool
  proposal : Port → Bool
  fault : Option Port
  firstFault : Bool
  later : Port → Nat → Bool
  initial : Port → State 1
  free : ∀ i, (initial i).phase = .free ∧ (initial i).transfer ≠ 65535

namespace BallotRun
variable (e : BallotRun)

def seen (j : Port) (t : Nat) :=
  if t = 6 then e.firstFault else e.later j t

def contribution (pads : Replay.Timeline Port Pins) (j : Port) (t d : Nat) (i : Port) :=
  if failed e.fault i then wire (e.seen j t) else past pads t d i

def network (pads : Replay.Timeline Port Pins) (j : Port) (t : Nat) :=
  Bank.sample (Layout.pair bank e.order e.delay j) (e.contribution pads j t)

def host (i : Port) (t : Nat) : Input :=
  { command := if t = 0 then 3 else 0
    startCount := (choice (e.proposal i)).left
    expectedGeneration := (e.initial i).generation }

theorem causal (p q : Replay.Timeline Port Pins) (t : Nat) (eq : Replay.Through t p q)
    (j : Port) : e.network p j t = e.network q j t := by
  apply congrArg (Bank.sample _)
  funext d i
  simp only [contribution,past,eq i (t-d) (Nat.sub_le t d)]

def circuit : Replay.Board Port where
  image _ := code 4
  initial := e.initial
  host := e.host
  connect := e.network
  causal := e.causal

theorem runtime (i : Port) (t : Nat) : (e.circuit.host i t).Runtime := by
  by_cases h : t = 0 <;> simp [Program.Streaming.Input.Runtime, circuit, host, h]

def device (i : Port) : Echo.Run 1 4 := e.circuit.device e.runtime i

def group : Group 1 4 bank (failed e.fault) e.proposal := ⟨fun i _ => e.device i⟩

variable (j : Port) (t : Nat)

def times (i : Port) := t - e.delay.lag i j

theorem bounded (i : Port) : e.delay.lag i j ≤ 3 := by
  have h := e.delay.bound i j
  split at h <;> omega

theorem tap (late : 3 ≤ t) :
    e.group.buses.taps (e.times j t) (fun _ => e.seen j t) =
      Layout.used e.delay j (e.contribution (Replay.drives e.circuit.evolve) j t) := by
  funext i
  have le := Nat.le_trans (e.bounded j i) late
  cases bad : failed e.fault i
  · simp [Buses.taps, Layout.used, contribution, bad, past, le, group, Group.buses,
      device, times, Replay.Board.device, Replay.drives]
  cases on : e.seen j t <;> simp [Buses.taps, Layout.used, contribution, bad, on, wire]

theorem contact (l : Nat) (late : l+3 ≤ t) :
    Contact e.group.buses l t (fun _ => e.seen j t) ((e.device j).input t).rawInputs := by
  refine ⟨e.times j t,?_,?_⟩
  · intro i _
    have h := e.bounded j i
    unfold times
    omega
  rw [e.tap j t (by omega)]
  exact Layout.coincidence bank e.order e.delay j _

theorem quiet (l r : Nat) : Quiet (e.device j) l r := by
  intro u _ _
  change (e.host j u).command ≠ 4
  by_cases h : u = 0 <;> simp [host,h]

theorem linked : e.group.Linked 0 (fun _ => e.firstFault) := by
  constructor
  · intro i _
    refine ⟨rfl,rfl,?_⟩
    change (e.initial i).canStart (e.host i 0) = true
    simp [State.canStart,host,(e.free i).1]
    exact (e.free i).2
  · intro i _
    exact e.contact i 6 2 (by decide)
  · intro i _
    exact ⟨_, e.contact i 14 11 (by decide)⟩
  exact fun i _ => e.quiet i _ _

def active := value (failed e.fault) e.proposal (fun _ => e.firstFault)

def records (v : Bool) : Prop :=
  ∀ u, 27 ≤ u → ∀ s, e.circuit.Run u s →
    ∀ i, failed e.fault i = false → Terminal (s i u) v

def Decides (v : Bool) : Prop :=
  (∀ u, ∃ s, e.circuit.Run u s) ∧
  Valid (failed e.fault) e.proposal v ∧
  Window e.group.buses 11 14 (fun _ => v) ∧ e.records v

theorem decide_iff (v : Bool) : e.Decides v ↔ (v = true ↔ Both bank e.active) := by
  obtain ⟨d,pred,valid,win,held⟩ := e.linked.finish (seven _)
  have record : e.records d := by
    intro u le s run i hi
    rw [e.circuit.determined run i u (Nat.le_refl _)]
    exact (held i hi).keep (show 27 ≤ u from le) (e.quiet i _ _)
  constructor
  · intro ok
    obtain ⟨i,_,hi⟩ := (seven e.fault).witness false
    obtain ⟨s,run⟩ := ok.1 27
    have eq := (ok.2.2.2 27 (by decide) _ run i hi).1.symm.trans
      (record 27 (by decide) _ run i hi).1
    have same : v = d := by cases v <;> cases d <;> simp_all
    rw [same]
    exact pred
  intro truth
  have eq : v = d := Bool.eq_iff_iff.mpr (truth.trans pred.symm)
  rw [eq]
  exact ⟨fun k => ⟨_,e.circuit.actual k⟩,valid,win,record⟩

end BallotRun

end Pinwheel.Collective.SingleBus
