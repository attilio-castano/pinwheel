import Pinwheel.Collective.SingleBusCut

/-! Pin windows, the final busy edge and all retained data. Share
the same end rule for the reader and for transmit-only programs. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady
open Flow.Quiet.CellRun

def output (v : Bool) := Comparison.sink (if v then 1 else 0)

structure Report (s : Nat → State a) (w : Wire) (t : Nat) (b : Sensor.Book) : Prop where
  pins : ∀ u, (s u).pins = output (w u)
  fetch : (s t).phase = .fetch
  done : ∀ u > t, (s u).phase = .completed ∧ Sensor.Holds (s u) b

variable {a n t d : Nat} {p : Program} {j : BitVec 7} {h : Sensor.Device a p}
  {w : Wire} {b : Sensor.Book}

theorem halt (ok : Sensor.Cut (h.state t) j 0 b) (last : p.fetch j.toNat = some .halt)
    (idle : p.idle = {}) (during : ∀ u ≤ t, (h.state u).pins = output (w u))
    (after : ∀ u > t, w u = false) : Report h.state w t b := by
  have ends : ∀ u ≥ t+1, (h.state u).phase = .completed ∧ Sensor.Holds (h.state u) b ∧
      (h.state u).pins = {} := by
    intro u hu
    induction hu
    · obtain ⟨pins,done⟩ := Comparison.halts (h:=h.toExecution) ⟨ok.phase,ok.pc⟩ last
      have go := h.go (t:=t) (by simp [ok.phase,Phase.busy])
      exact ⟨done,ok.book.keep go (by simp [State.timedOut,ok.phase]) (by simp [State.captures,ok.phase]),
      pins.trans idle⟩
    rename_i u _ ih
    obtain ⟨done,book,pins⟩ := ih
    have go := h.finished done
    refine ⟨?_,book.keep go (by simp [State.timedOut,done]) (by simp [State.captures,done]),?_⟩
    all_goals simp [go,clock,engine,done,pins]
  refine ⟨?_,ok.phase,fun u hu => ⟨(ends u hu).1,(ends u hu).2.1⟩⟩
  intro u
  by_cases le : u ≤ t
  · exact during _ le
  have gt : u > t := by omega
  rw [after u gt]
  exact (ends u gt).2.2

theorem Silent.fire (ok : Silent h t j 0) (lo : 2 ≤ d) (hi : d ≤ 257)
    (row : p.fetch j.toNat = some (say d).op)
    (last : p.fetch (j+1).toNat = some .halt) (idle : p.idle = {}) :
    Report h.state (pulse (t+1+d)) (t+1+d+4) (.collecting []) := by
  obtain ⟨⟨a0,a1⟩,cut,end0⟩ := emit (h:=h.toExecution) (r:=say d) ok.cut row rfl rfl rfl
  have first : (say d).firstHigh (t+1) = t+1+d := by simp [Row.firstHigh,say,Fin.val_ofNat]; omega
  have endAt : t+1+(say d).period = t+1+d+4 := by simp [Row.period,say,Fin.val_ofNat]; omega
  rw [first] at a0 a1
  rw [endAt] at a1 cut end0
  apply halt ((clean (ok.normal _)).mp cut) last idle
  · intro u hu
    by_cases e : u < t+1+d
    · rw [pulse,decide_eq_false (by omega)]
      by_cases early : u < t+1
      · exact ok.idle u (by omega) early
      exact a0 u (by omega) e
    by_cases hot : u < t+1+d+4
    · rw [pulse,decide_eq_true (by omega)]
      exact a1 u (by omega) hot
    rw [pulse,decide_eq_false (by omega),show u=t+1+d+4 by omega]
    exact end0
  intro u hu
  exact decide_eq_false (by omega)

theorem Silent.read (ok : Silent h t j 1) (op : p.fetch j.toNat = some take.op)
    (last : p.fetch (j+1).toNat = some .halt) (idle : p.idle = {}) :
    Report h.state (fun _ => false) (t+1+4) (.queued [Sensor.raw h (t+1)]) := by
  have tr := ((clean (ok.normal _)).mp ok.cut).receive (r:=take) op rfl (by decide) (by decide)
  have cut : Sensor.Cut (h.state (t+1+4)) (j+1) 0 (.queued [Sensor.raw h (t+1)]) := by
    simpa [Sensor.values,Sensor.picked,take,Sensor.Row.period,List.range_succ] using tr.cut
  refine halt cut last idle ?_ (fun _ _ => rfl)
  intro u hu
  by_cases e : u < t+1
  · exact ok.idle _ (by omega) e
  rcases Nat.eq_or_lt_of_le hu with end0|hi
  · rw [end0]
    exact tr.pins
  have pins := tr.drive (u:=u) (by omega) hi
  rw [pins]
  split <;> rfl

theorem stays {u : Nat} (h : Sensor.Device a p) (shut : (h.input u).command = 0)
    (off : (h.state u).phase.busy = false) : (h.state (u+1)).phase.busy = false := by
  rw [h.transition]
  cases ph : (h.state u).phase <;> simp [ph,Phase.busy] at off
  all_goals simp [step,(h.runtime u).1,shut,clock,engine,ph,Phase.busy]

theorem Report.busy (ok : Report h.state w t b)
    (shut : ∀ u > 90, (h.input u).command = 0) (u : Nat) (lo : 90 < u) :
    (h.state u).phase.busy = decide (u ≤ t) := by
  by_cases hi : u ≤ t
  · rw [decide_eq_true hi,← Bool.not_eq_false]
    intro off
    have kept : ∀ v ≥ u, (h.state v).phase.busy = false := by
      intro v hv
      induction hv
      · exact off
      rename_i k hk ih
      exact stays h (shut k (Nat.lt_of_lt_of_le lo hk)) ih
    simpa [ok.fetch,Phase.busy] using kept t hi
  rw [(ok.done u (by omega)).1,decide_eq_false hi]
  rfl

end Pinwheel.Collective.SingleBus
