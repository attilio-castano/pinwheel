import Pinwheel.Collective.FinalPrograms

/-! An output cell's last boundary is itself a fetch. Let E be the
next edge. The offer transmitter strobes at E+6. The need transmitter
must see a veto by E or wait for a common match and strobe at E+10. -/
namespace Pinwheel.Collective.Compatibility.Final

open Program.StreamingReady Comparison Pipeline

variable {a k t : Nat} {p : Program} {h : Execution a p} {x : Local k}
variable {o : O a} {n : N a} {d : A a} {r : R a}

def mask (i : Nat) : Pins :=
  if i = 6 then sink 2 else if i = 10 then held else {}

def still (h : Execution a p) (k : Nat) :=
  ∀ i, 91 ≤ i → i < stop k → (h.input i).command ≠ 3

def Done (h : Execution a p) (f : Nat) := (h.state (f+1)).phase = .completed

theorem bound (k : Nat) : 338 ≤ final k := by unfold final base; omega

theorem strobe (out : Sent o true x) :
    (∀ i, i < 12 → (o.state (final k+i)).pins = mask i) ∧ Done o (final k+11) := by
  have f : Fetch (o.state (base k)) 2 := out.fetch
  obtain ⟨a, step⟩ := emitPulse f (cell := pulseAt 4 2) rfl
  have f' : Fetch (o.state (final k+7)) 3 := step
  obtain ⟨b, last⟩ := pulse f' (cell := pulseAt 0 1) rfl rfl
  have sent : Emits o (final k) (List.ofFn (fun i : Fin 12 => mask i.val)) := a.append b
  refine ⟨?_, (halts last rfl).2⟩
  intro i hi
  exact (sent.get i (by rw [List.length_ofFn]; exact hi)).trans (List.getElem_ofFn _)

theorem quiet (out : Sent n false x) :
    Fetch (n.state (final k+1)) 2 ∧
      (n.state (final k)).pins = {} ∧ (n.state (final k+1)).pins = {} := by
  have fetch : Fetch (n.state (base k - 1 + 1)) 1 := by
    rw [show base k - 1 + 1 = base k by unfold base; omega]
    exact out.fetch
  have step := Pipeline.delay (f := base k - 1) fetch (x := {}) rfl
  have s : base k - 1 + 3 = final k+1 := by unfold final base; omega
  refine ⟨by rw [← s]; exact step.fetch, ?_, ?_⟩
  all_goals apply step.drive <;> omega

theorem response (out : Sent n false x) (wait : Match n lowX (final k) t)
    (keep : still n k) :
    Done n (t+7) ∧ ∀ j, final k ≤ j → j < stop k →
      (n.state j).pins = if j = t+6 then sink 2 else {} := by
  obtain ⟨cut, a, b⟩ := quiet out
  have step := waitRun cut (x := {}) rfl rfl wait
  obtain ⟨pins, last⟩ := pulse step.fetch (cell := pulseAt 0 2) rfl rfl
  have pin : Emits n (t+4) [{}, {}, sink 2, {}] := pins
  obtain ⟨idle, done⟩ := halts last rfl
  refine ⟨done, ?_⟩
  intro j lo hi
  have ini := wait.1
  by_cases early : j < t+4
  · rw [if_neg (by omega)]
    by_cases valid : final k+2 ≤ j
    · exact step.drive _ valid (by omega)
    rcases (show j = final k ∨ j = final k+1 by omega) with rfl | rfl <;> assumption
  by_cases later : t+8 ≤ j
  · rw [if_neg (by omega)]
    have bnd := bound k
    exact (idleAfter (t := t+8) (f := j) (Or.inl done) idle
      (fun i l u => keep i (by omega) (by omega)) later).1
  rcases (show j = t+4 ∨ j = t+5 ∨ j = t+6 ∨ j = t+7 by omega) with rfl | rfl | rfl | rfl
  · rw [if_neg (by omega)]; exact pin.1
  · rw [if_neg (by omega)]; exact pin.2.1
  · rw [if_pos rfl]; exact pin.2.2.1
  rw [if_neg (by omega)]; exact pin.2.2.2.1

theorem remember (armed : alert.Waiting (d.state 100) 3)
    (first : Match d alert.guard 98 t) (keep : still d k) :
    Done d (t+4) ∧ ∀ j, 100 ≤ j → j < stop k →
      (d.state j).pins = if t+4 ≤ j then held else {} := by
  have result := Sensor.run armed rfl first
  obtain ⟨idle, done⟩ := halts result.fetch rfl
  refine ⟨done, ?_⟩
  intro j lo hi
  split
  · rename_i late
    by_cases eq : j = t+4
    · rw [eq]; exact result.marker
    have low := first.1
    exact (idleAfter (t := t+5) (f := j) (Or.inl done) idle
      (fun i l u => keep i (by omega) (by omega)) (by omega)).1
  exact result.before j lo (by omega)

def signal (x y : Bool) := BitVec.ofNat 2 (x.toNat + 2*y.toNat)

theorem inputs : ∀ x y, (signal x y)[0] = x ∧
    lowX.matches (signal x y) = !x ∧ lowY.matches (signal x y) = !y ∧
    alert.guard.matches (signal x y) = (x && y) := by decide +kernel

variable {m : Nat}

structure Group (m a : Nat) where
  o : Fin m → O a
  n : Fin m → N a
  d : Fin m → A a
  r : Fin m → R a

namespace Group

def high (h : Execution a p) (t pin : Nat) := !(h.state t).pins.enabled.getLsbD pin

def line (b : Group m a) (t : Nat) :=
  decide (∀ i, high (b.o i) t 0 ∧ high (b.n i) t 1)

structure Wired (b : Group m a) : Prop where
  detect : ∀ i t, ((b.d i).input t).rawInputs = signal (b.line t) (high (b.n i) t 0)
  listen : ∀ i t, ((b.r i).input t).rawInputs = signal (b.line t) (high (b.o i) t 1)
  poll : ∀ i t, ((b.n i).input t).rawInputs = signal (high (b.d i) t 0) true

variable {b : Group m a} {z : Profile m k} {i : Fin m}

def Reports (r : R a) (k : Nat) (x : Bool) :=
  (r.state (sample k+2)).rxEvent = [x] ∧
  (r.state (sample k+3)).rx.Contents [bit x] ∧
  Done r (sample k+4)

theorem report (wired : b.Wired) (oSent : Sent (b.o i) true x)
    (start : Single (b.r i) 91 0) : Reports (b.r i) k (b.line (sample k)) := by
  have marked := (strobe oSent).1
  have tap (t : Nat) : listen.guard.matches ((b.r i).input t).rawInputs =
      ((b.o i).state t).pins.enabled.getLsbD 1 := by
    rw [wired.listen]
    change lowY.matches _ = _
    rw [(inputs _ _).2.2.1, high, Bool.not_not]
  have first : Match (b.r i) listen.guard 98 (sample k) := by
    have low := bound k
    unfold sample
    refine ⟨by omega, ?_, ?_⟩
    · rw [tap, marked 6 (by decide)]
      rfl
    intro t lo hi
    rw [tap]
    by_cases active : t < final k
    · exact oSent.second lo active
    rw [show t = final k+(t-final k) by omega, marked _ (by omega)]
    simp [mask, show t-final k ≠ 6 by omega, show t-final k ≠ 10 by omega]
  have got := Sensor.run (armR start) rfl first
  have value := got.records rfl
  rw [wired.listen, (inputs _ _).1] at value
  exact ⟨value.1, value.2, (halts got.fetch rfl).2⟩

end Group
end Pinwheel.Collective.Compatibility.Final
