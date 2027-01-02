import Pinwheel.Collective.SensorCycle

/-! A bounded receiver is a whole train at fixed pitch, with all bits
retained in one chunk. Neither TX service nor intermediate RX is needed. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady
open Pipeline (Execution ticking sampling)

variable {a t u n i k : Nat} {p : Program} {s : State a} {h : Device a p}
  {j : BitVec 7} {xs : List Bool} {b : Book} {z : Pins} {r : Row}

theorem At.train (ok : At (h.state t) j (n+1) (.collecting xs) r .boundary r.base)
    (on : r.receive) (room : xs.length+n < 32) (past : 1 ≤ t) :
    Train h r j t (n+1) xs := by
  induction n generalizing t xs
  · obtain ⟨first,last⟩ := ok.cycle on room past
    obtain ⟨cut,pins⟩ := last.exit (fun _ => rfl)
    rw [Nat.sub_add_cancel (by unfold Row.period; omega : 1 ≤ t+r.period)] at cut pins
    simp only [on,Bool.toNat_true,Nat.sub_self,after,↓reduceIte] at cut
    constructor
    · intro i lt
      simpa [show i=0 by omega] using first
    · simpa [values_cons,values] using cut
    simpa using pins
  rename_i n ih
  obtain ⟨first,last⟩ := ok.cycle on room past
  have now := last.repeat on
  rw [Nat.sub_add_cancel (by unfold Row.period; omega : 1 ≤ t+r.period)] at now
  simp [after] at now
  have tail := ih now (by simp; omega) (by omega)
  have plus : t+r.period*(n+2) = t+r.period+r.period*(n+1) := by
    rw [Nat.mul_succ]
    omega
  constructor
  · intro i lt
    cases i
    · simpa using first
    rename_i i
    rw [Nat.mul_succ, show t+(r.period*i+r.period) = t+r.period+r.period*i by omega]
    exact tail.cells _ (by omega)
  · rw [plus,values_cons]
    simpa only [List.append_assoc,List.singleton_append] using tail.cut
  rw [plus]
  exact tail.pins

theorem Cut.receive (ok : Cut (h.state t) j n (.collecting []))
    (row : p.fetch j.toNat = some r.op) (on : r.receive)
    (pos : 0 < n) (room : n ≤ 32) :
    Train h r j (t+1) n [] := by
  cases n
  · contradiction
  exact (ok.row row (fun _ => pos)).train on (by simp; omega) (by omega)

theorem Train.drive (tr : Train h r j t n xs) (lo : t ≤ u) (hi : u < t+r.period*n) :
    (h.state u).pins = if (u-t)%r.period < r.low.val+2 then r.base else r.top := by
  have pos : 0 < r.period := by unfold Row.period; omega
  have short : (u-t)/r.period < n := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
    omega
  have rem := Nat.mod_lt (u-t) pos
  have sum := Nat.mod_add_div (u-t) r.period
  obtain ⟨base,top⟩ := tr.cells _ short
  split
  · exact base _ (by omega) (by omega)
  exact top _ (by omega) (by omega)

end Pinwheel.Collective.Sensor
