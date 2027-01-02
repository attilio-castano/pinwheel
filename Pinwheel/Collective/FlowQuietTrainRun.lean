import Pinwheel.Collective.FlowQuietRepeat

/-! Compose unguarded rows and read the resulting periodic train
at arbitrary clocks, including the fetch at the end. -/
namespace Pinwheel.Collective.Flow.Quiet

namespace CellRun
open Program.StreamingReady
open Pipeline (Execution ticking sampling)
open Comparison (Fetch sink)

variable {a t u n k i : Nat} {p : Program} {h : Execution a p}
  {j : BitVec 7} {r : Row} {ph : Phase} {z : BitVec 3}

def level (r : Row) (k : Nat) :=
  if k%r.period < r.low.val+2 then r.base else r.top

def block (mask : BitVec 3) (w : Nat) : Row :=
  {stream := false, base := mask, top := mask, low := Fin.ofNat 256 (w-259),
   high := Fin.ofNat 256 (min w 259-4)}

theorem Series.point (s : Series h r j t n) (lo : t ≤ u) (hi : u < t+r.period*n) :
    (h.state u).pins = sink (level r (u-t)) := by
  have pos : 0 < r.period := by unfold Row.period; omega
  have small : (u-t)/r.period < n := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    omega
  obtain ⟨base,top⟩ := s.cycles _ small
  have rem := Nat.mod_lt (u-t) pos
  have sum := Nat.mod_add_div (u-t) r.period
  unfold Row.firstHigh at base top
  unfold level
  split
  · exact base _ (by omega) (by omega)
  exact top _ (by omega) (by omega)

theorem stream (b : Cut (h.state t) j n) (row : p.fetch j.toNat = some r.op)
    (pos : 0 < n) (plain : r.test = none) (silent : r.receive = false) (active : r.stream) :
    Series h r j (t+1) n := by
  cases n
  · omega
  exact series (fetch b row (fun _ => pos)) plain silent active

theorem emit (b : Cut (h.state t) j n) (row : p.fetch j.toNat = some r.op)
    (plain : r.test = none) (silent : r.receive = false) (one : r.stream = false) :
    Cycle h r (t+1) ∧ Cut (h.state (t+1+r.period)) (j+1) n ∧
      (h.state (t+1+r.period)).pins = sink r.base := by
  have y := once (fetch b row (by simp [one])) plain silent (by simp [one])
  simpa [one] using y

theorem length {w : Nat} (lo : 4 ≤ w) (hi : w ≤ 514) :
    1+(block z w).period = w := by
  simp only [block,Row.period,Fin.val_ofNat]
  omega

theorem constant {w : Nat} (b : Cut (h.state t) j n)
    (row : p.fetch j.toNat = some (block z w).op) (lo : 4 ≤ w) (hi : w ≤ 514) :
    Cut (h.state (t+w)) (j+1) n ∧ Drives h z (t+1) (t+w+1) := by
  obtain ⟨⟨a,c⟩,next,base⟩ := emit (r:=block z w) b row rfl rfl rfl
  rw [show t+1+(block z w).period=t+w by rw [Nat.add_assoc,length lo hi]] at next c base
  refine ⟨next,?_⟩
  intro i l u0
  by_cases d : i < (block z w).firstHigh (t+1)
  · exact a i l d
  by_cases m : i < t+w
  · exact c i (by omega) m
  rw [show i=t+w by omega,base]
  rfl

theorem lead {w : Nat} (ok : Signal.Accepted h t n) (idle : p.idle = {})
    (row : p.fetch 0 = some (block 0 w).op) (lo : 4 ≤ w) (hi : w ≤ 514) :
    Cut (h.state (t+1+w)) 1 n ∧ Drives h 0 (t+1) (t+2+w) := by
  obtain ⟨b,start⟩ := begin ok idle
  obtain ⟨cut,wire⟩ := constant (w:=w) (z:=0) b row lo hi
  refine ⟨cut,?_⟩
  intro i a d
  rcases Nat.eq_or_lt_of_le a with e|e
  · rw [← e,start]
    rfl
  exact wire _ e (by omega)

structure Launch (h : Execution a p) (n : Nat) : Prop where
  accepted : Signal.Accepted h 90 n
  idle : p.idle = {}
  before : ∀ i ≤ 90, (h.state i).pins = {}
  single : ∀ i > 90, (h.input i).command ≠ 3

structure Done (h : Execution a p) (t : Nat) : Prop where
  completed : (h.state (t+1)).phase = .completed
  after : ∀ i > t, (h.state i).pins = {}

theorem finish (run : Launch h n) (past : 90 ≤ t)
    (cut : Fetch (h.state t) j) (last : p.fetch j.toNat = some .halt) :
    Done h t := by
  obtain ⟨idle,done⟩ := Comparison.halts cut last
  rw [run.idle] at idle
  refine ⟨done,?_⟩
  intro i hi
  exact Signal.silent (h:=h) (t:=t+1) ⟨Or.inl done,idle⟩ run.idle
    (fun k hk => run.single k (by omega)) hi

end CellRun

end Pinwheel.Collective.Flow.Quiet
