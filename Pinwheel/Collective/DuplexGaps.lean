import Pinwheel.Collective.DuplexPacket
import Pinwheel.Collective.WaitClock

/-! Read a second counter between the relay drain pulses. The shared line is free on both intervening ticks. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot)

variable {a t n j : Nat} {p : Program} {h : Execution a p}

variable {k : Nat} {u : Cursor}

def Dots (h : Execution a p) (t n : Nat) :=
  ∀ i, i ≤ n → relay.matchAt h (t+i*4) = true

theorem gaps (on : On relay h t u (n+1)) (op : u.due = 0)
    (hits : Dots h t n) (halt : p.fetch 1 = some .halt) (release : p.idle = {})
    (time : j = t+k*4+2 ∨ j = t+k*4+3)
    (no : ∀ i, t ≤ i → i < j → (h.input i).command ≠ 3) :
    out h j = false := by
  induction k generalizing t n u
  · have a := hits 0 (Nat.zero_le _)
    cases n
    · have e := (on.last a op halt).silence j (by omega) (by change j < t+4; omega)
      exact Inhibit.out_pin (s:=false) e
    · have e := (on.normal a op (Nat.succ_pos _)).2 j (by omega) (by change j < t+4+2; omega)
      rw [Inhibit.out_pin e]
      exact decide_eq_false (by change ¬ t+4 ≤ j; omega)
  rename_i k ih
  have a := hits 0 (Nat.zero_le _)
  cases n
  · have e := on.last a op halt
    have f := idleAfter (h:=h) (.inl e.done) e.rest (f:=j)
      (fun i lo hi => no i (by change t+4+1 ≤ i at lo; omega) hi)
      (by change t+4+1 ≤ j; omega)
    exact Inhibit.out_pin (s:=false) (f.1.trans release)
  rename_i n
  have go := (on.normal a op (Nat.succ_pos _)).1
  apply ih go rfl _ (by change j = t+4+k*4+2 ∨ j = t+4+k*4+3; omega)
    (fun i lo hi => no i (by change t+4 ≤ i at lo; omega) hi)
  intro i le
  rw [show t+relay.stride+i*4 = t+(i+1)*4 by change t+4+i*4 = _; omega]
  exact hits (i+1) (Nat.succ_le_succ le)

end Pinwheel.Collective.Duplex
