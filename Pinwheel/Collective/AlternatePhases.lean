import Pinwheel.Collective.AlternateRhythm

/-! Two clock pins with opposite masks form the early phase.
One forms the late phase. Different clamps take over at the
blank and then release in interleaved single ticks. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}
variable {a b z : Spare bus} {v : Fin 3}

def phaseA (a b : Spare bus) (h : Execution bus p) (v : Fin 3) (i : Nat) :=
  a.on i ∧ b.on i ∧ high h i v

def phaseB (z : Spare bus) (h : Execution bus p) (v : Fin 3) (i : Nat) :=
  z.on i ∧ high h i v

theorem phaseA.cell (early : a.runs .early t n) (cut : b.runs .cut t n)
    (stop : Clamp h (t+8*n+8) n) (le : j ≤ n) (lt : d < 8) (v : Fin 3) :
    phaseA a b h v (t+2+8*j+d) ↔ d < 2 := by
  unfold phaseA
  by_cases edge : t+8*n+8 ≤ t+2+8*j+d
  · exact iff_of_false (fun yes => stop.shut edge (by omega) v yes.2.2) (by omega)
  rw [and_iff_left (stop.before (by omega) v)]
  by_cases small : d ≤ 6
  · rw [show t+2+8*j+d = t+8*j+(d+2) by omega,early.showAt le (by omega) (by omega),
      cut.showAt le (by omega) (by omega)]
    simp [Duty.passes]
    omega
  rw [show t+2+8*j+d = t+8*(j+1)+1 by omega,early.showAt (by omega) (by decide) (by decide)]
  exact iff_of_false (fun yes => by have bad := yes.1; contradiction) (by omega)

theorem phaseB.cell (late : z.runs .late t n) (stop : Clamp h (t+8*n+6) n)
    (lt : j < n) (bound : d < 8) (v : Fin 3) :
    phaseB z h v (t+6+8*j+d) ↔ d < 2 := by
  rw [phaseB,and_iff_left (stop.before (by omega) v)]
  by_cases small : d ≤ 2
  · rw [show t+6+8*j+d = t+8*j+(d+6) by omega,late.showAt (by omega) (by omega) (by omega)]
    simp [Duty.passes]
    omega
  rw [show t+6+8*j+d = t+8*(j+1)+(d-2) by omega,late.showAt lt (by omega) (by omega)]
  simp [Duty.passes]
  omega

theorem phaseA.rhythm (early : a.runs .early t n) (cut : b.runs .cut t n)
    (stop : Clamp h (t+8*n+8) n) (v : Fin 3) :
    Rhythm (phaseA a b h v) 8 (t+2) (n+1) 1 n := by
  refine ⟨?_,fun j lt d small => cell early cut stop (Nat.le_of_lt_succ lt) small v,?_,?_⟩
  · exact fun _ lo hi on => Spare.up early (by omega) hi on.1
  · intro i lo hi on; exact stop.shut (by omega) (by omega) v on.2.2
  intro j le
  refine ⟨early.final (by omega),cut.final (by omega),?_⟩
  rw [show t+2+8*(n+1)+1+4*j = t+8*n+8+3+4*j by omega]
  exact stop.pass le _

theorem phaseB.rhythm (late : z.runs .late t n) (stop : Clamp h (t+8*n+6) n)
    (v : Fin 3) : Rhythm (phaseB z h v) 12 (t+6) n 3 n := by
  refine ⟨?_,fun j lt d small => cell late stop lt small v,?_,?_⟩
  · exact fun _ lo hi on => Spare.down late (by omega) hi on.1
  · intro i lo hi on; exact stop.shut (by omega) (by omega) v on.2
  intro j le
  refine ⟨late.final (by omega),?_⟩
  rw [show t+6+8*n+3+4*j = t+8*n+6+3+4*j by omega]
  exact stop.pass le _

end Pinwheel.Collective.Alternate
