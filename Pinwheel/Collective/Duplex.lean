import Pinwheel.Collective.Sense

/-! The start time of a duplex vote is the larger of two clocks.
The first clock is set by the drive-wait. The second is the time
at which the host makes one dummy TX bit readable. Pin 0 carries
the dummy (one for release). The high phase drives the other pins
while the engine waits for the sample. -/
namespace Pinwheel.Collective.Pipeline

open Program.StreamingReady Comparison

variable {a f h t d u : Nat} {p : Program} {q : Execution a p} {j : BitVec 7}
variable {g : Guard} {s : Sensor}

theorem Single.waitFor (start : Single q (f+1) j)
    (row : p.fetch j.toNat = some (.driveWait {} g)) (safe : g.limit = .unbounded)
    (first : Match q g f h) : Single q (h+3) (j+1) := by
  have result := waitRun start.cut row safe first
  refine ⟨result.fetch, result.count.trans start.one, ?_⟩
  have base : Comparison.Empty (q.state (f+2)) := by
    have busy : (q.state (f+1)).phase.busy := by simp [start.cut.1, Phase.busy]
    have keep := start.empty.noPush (d := q) busy (by simp [State.captures, start.cut.1])
    rw [ticking q busy] at keep ⊢
    simp [Comparison.Empty, clock, engine, start.cut.1, start.cut.2, row, start.empty.1, start.empty.2.1]
    exact keep
  have step (i : Nat) (lo : f ≤ i) (hi : i ≤ h) (e : Comparison.Empty (q.state (i+2))) :
    Comparison.Empty (q.state (i+3)) := by
    obtain ⟨ph, _, op, _, _⟩ := waitThrough start.cut row safe lo
      (fun l a b => first.2.2 _ a (by omega))
    have busy : (q.state (i+2)).phase.busy := by simp [ph, Phase.busy]
    have keep := e.noPush (d := q) busy (by simp [State.captures, op, Instruction.isStream])
    rw [ticking q busy] at keep ⊢
    cases ready : (q.state (i+2)).waitReady <;>
      simp [Comparison.Empty, clock, engine, ready, ph, op, e.1, e.2.1, Instruction.guard, safe,
      WaitLimit.expires, Instruction.isStream]
    all_goals exact keep
  apply step h first.1 (Nat.le_refl _)
  suffices all : ∀ i, f ≤ i → i ≤ h → Comparison.Empty (q.state (i+2)) from all h first.1 (Nat.le_refl _)
  intro i lo hi
  induction lo
  · exact base
  rename_i u low ih
  exact step _ low (by omega) (ih (by omega))

namespace Sensor

def duplex (g : Guard) (d : Fin 256) (top : BitVec 3) : Sensor :=
  {guard := g, top, lead := d, transmit := true, receive := true}

/-- While the stream is blocked, the boundary pins are stable. Once
credit arrives the next reservation takes a one, releasing TX. -/
def Blocked (s : Sensor) (q : Execution a p) (f u h : Nat) :=
  ∀ t, f ≤ t → t ≤ h → (q.state t).phase = .boundary → (q.state t).current = s.read →
    ((q.state t).canReserve ↔ u ≤ t) ∧ (u ≤ t → (q.state t).selectedTx.data[31])

def Queued (s : Sensor) (st : State a) (j : BitVec 7) :=
  st.phase = .boundary ∧ st.pc = j ∧ st.current = s.read ∧ st.remaining = 1 ∧
  st.pins = sink s.marker ∧ Comparison.Empty st

def Low (s : Sensor) (st : State a) (j : BitVec 7) (d : Nat) :=
  st.phase = .low ∧ st.pc = j ∧ st.current = s.read ∧ st.remaining = 1 ∧
  st.pins = sink s.marker ∧ st.cellBit ∧ st.countdown.toNat = d ∧ Comparison.Empty st

private theorem stall (pre : s.Queued (q.state t) j) (blocked : (q.state t).canReserve = false) :
    s.Queued (q.state (t+1)) j := by
  obtain ⟨ph, pc, op, n, pins, e⟩ := pre
  have busy : (q.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := q) busy (by simp [State.captures, ph])
  rw [ticking q busy] at keep ⊢
  simp [Queued, Comparison.Empty, clock, engine, ph, pc, op, pins, n, e.1, e.2.1, blocked]
  exact keep

private theorem queued (start : Single q t j) (row : p.fetch j.toNat = some s.read)
    (slot : s.Blocked q f u h) (init : f ≤ t+1)
    (lo : t+1 ≤ d) (hi : d ≤ h) (wait : d ≤ max (t+1) u) :
    s.Queued (q.state d) j := by
  induction lo
  · exact prepare start.cut row start.one start.empty
  rename_i i low ih
  have hold := ih (by omega) (by omega)
  apply stall hold
  change t+1 ≤ i at low
  exact Bool.eq_false_iff.mpr fun yes => by
    have := (slot i (by omega) (by omega) hold.1 hold.2.2.1).1.mp yes
    omega

private theorem beginLow (pre : s.Queued (q.state t) j) (uses : s.transmit)
    (clear : s.marker = 0) (ok : (q.state t).canReserve)
    (one : (q.state t).selectedTx.data[31]) : s.Low (q.state (t+1)) j s.lead.val := by
  obtain ⟨ph, pc, op, n, _, e⟩ := pre
  have busy : (q.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := q) busy (by simp [State.captures, ph])
  rw [ticking q busy] at keep ⊢
  simp [Low, Comparison.Empty, clock, engine, ph, pc, op, n, ok, one, e.1, e.2.1, read,
    cell, State.lastCell, Instruction.isStream, Instruction.cell, uses, clear,
    Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, sink]
  exact keep

private theorem laterLow (pre : s.Low (q.state t) j (d+1)) : s.Low (q.state (t+1)) j d := by
  obtain ⟨ph, pc, op, n, pins, value, count, e⟩ := pre
  have busy : (q.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := q) busy (by simp [State.captures, ph, op, read, Instruction.hasHighGuard])
  have nz : (q.state t).countdown ≠ 0#8 := by intro h; simp [h] at count
  rw [ticking q busy] at keep ⊢
  simp [Low, Comparison.Empty, clock, engine, ph, pc, op, n, pins, value, nz, e.1, e.2.1]
  exact ⟨by omega, keep⟩

private theorem release : ∀ v : BitVec 3, v[0] = false → v &&& 6#3 = v := by decide +kernel

private theorem enterWait (pre : s.Low (q.state t) j 0) (uses : s.transmit)
    (free : s.top[0] = false) : s.Waiting (q.state (t+1)) j := by
  obtain ⟨ph, pc, op, n, pins, value, count, e⟩ := pre
  have busy : (q.state t).phase.busy := by simp [ph, Phase.busy]
  have keep := e.noPush (d := q) busy (by simp [State.captures, ph, op, read, Instruction.hasHighGuard])
  have cd : (q.state t).countdown = 0#8 := BitVec.eq_of_toNat_eq count
  rw [ticking q busy] at keep ⊢
  simp [Waiting, Comparison.Empty, clock, engine, ph, pc, op, n, value, cd, e.1, e.2.1, read,
    cell, State.highPins, State.lastCell, Instruction.hasHighGuard, Instruction.isStream,
    Instruction.cell, uses, Program.Streaming.Cell.dataPins, Program.Streaming.Cell.basePins, sink]
  exact ⟨release s.top free, keep⟩

private theorem duringLow (pre : s.Low (q.state t) j d) (n : Nat)
    (lo : t ≤ n) (hi : n ≤ t+d) : s.Low (q.state n) j (t+d-n) := by
  induction lo
  · simpa using pre
  rename_i i low ih
  have step := ih (by omega)
  rw [show t+d-i = t+d-(i+1)+1 by omega] at step
  exact laterLow step

theorem awaitCredit (start : Single q t j) (row : p.fetch j.toNat = some s.read)
    (uses : s.transmit) (clear : s.marker = 0) (free : s.top[0] = false)
    (slot : s.Blocked q f u h) (init : f ≤ t+1) (le : max (t+1) u ≤ h) :
    (∀ i, t+1 ≤ i → i ≤ max (t+1) u+s.lead.val+1 → (q.state i).pins = {}) ∧
    s.Waiting (q.state (max (t+1) u+s.lead.val+2)) j := by
  let b := max (t+1) u
  have bound : b ≤ h ∧ t+1 ≤ b ∧ u ≤ b := ⟨le, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have atB := queued start row slot init bound.2.1 le (Nat.le_refl _)
  obtain ⟨ok, one⟩ := slot b (by omega) le atB.1 atB.2.2.1
  have low := beginLow atB uses clear (ok.mpr bound.2.2) (one bound.2.2)
  constructor
  · intro i lo hi
    have pin : (q.state i).pins = sink s.marker := by
      by_cases earlier : i ≤ b
      · exact (queued start row slot init lo (Nat.le_trans earlier le) earlier).2.2.2.2.1
      change i ≤ b+s.lead.val+1 at hi
      exact (duringLow low i (by omega) (by omega)).2.2.2.2.1
    rw [pin, clear]
    rfl
  have done := duringLow low (b+1+s.lead.val) (by omega) (by omega)
  rw [Nat.sub_self] at done
  rw [show max (t+1) u + s.lead.val + 2 = b+1+s.lead.val+1 by unfold b; omega]
  exact enterWait done uses free

end Sensor

/-- A pulse recognized by time h has a first occurrence. -/
theorem firstMatch (le : f ≤ h) (yes : g.matches (q.input h).rawInputs) :
    ∃ t, t ≤ h ∧ Match q g f t := by
  induction h using Nat.strongRecOn
  rename_i h ih
  by_cases b : ∃ i, f ≤ i ∧ i < h ∧ g.matches (q.input i).rawInputs
  · obtain ⟨i, lo, hi, on⟩ := b
    obtain ⟨t, ht, first⟩ := ih i hi lo on
    exact ⟨t, by omega, first⟩
  exact ⟨h, Nat.le_refl _, le, yes, fun i lo hi => Bool.eq_false_iff.mpr fun x => b ⟨i, lo, hi, x⟩⟩

/-- No observation of the first match or the vote is
required of the host. A late match uses already posted credit. -/
structure Duplex (q : Execution a p) (j : BitVec 7) (g : Guard) (s : Sensor)
    (f u d : Nat) : Prop where
  start : Single q (f+1) j
  wait : p.fetch j.toNat = some (.driveWait {} g)
  safe : g.limit = .unbounded
  stream : p.fetch (j+1).toNat = some s.read
  uses : s.transmit
  clear : s.marker = 0
  free : s.top[0] = false
  slot : s.Blocked q f u (d+4)
  due : u ≤ d+4

variable (arm : Duplex q j g s f u d)
include arm

theorem Duplex.trigger (hit : Match q g f h) (before : h ≤ d) :
    (∀ t, f+2 ≤ t → t ≤ max (h+4) u+s.lead.val+1 → (q.state t).pins = {}) ∧
    s.Waiting (q.state (max (h+4) u+s.lead.val+2)) (j+1) := by
  have a := hit.1
  have load := arm.start.waitFor arm.wait arm.safe hit
  obtain ⟨still, active⟩ := Sensor.awaitCredit load arm.stream arm.uses arm.clear arm.free
    arm.slot (by omega) (by have := arm.due; omega)
  refine ⟨?_, active⟩
  intro t lo hi
  by_cases h' : t ≤ h+3
  · exact (waitRun arm.start.cut arm.wait arm.safe hit).drive _ lo h'
  exact still t (by omega) hi

/-- Even without a match by d, this endpoint cannot affect a
neighbor's decision to trigger up through d with one clock of skew. -/
theorem Duplex.quiet (lo : f+2 ≤ t) (hi : t ≤ d+1) (credit : d ≤ u+s.lead.val) :
    (q.state t).pins = {} := by
  by_cases active : ∃ i, f ≤ i ∧ i < t-2 ∧ g.matches (q.input i).rawInputs
  · obtain ⟨i, a, b, yes⟩ := active
    obtain ⟨k, early, hit⟩ := firstMatch (q := q) (g := g) a yes
    exact (arm.trigger hit (by omega)).1 _ lo (by omega)
  have misses : ∀ i, f ≤ i → i < t-2 → g.matches (q.input i).rawInputs = false :=
    fun i a b => Bool.eq_false_iff.mpr fun hit => active ⟨i, a, b, hit⟩
  rw [show t = t-2+2 by omega]
  exact (waitThrough arm.start.cut arm.wait arm.safe (by omega) misses).2.2.2.1

end Pinwheel.Collective.Pipeline
