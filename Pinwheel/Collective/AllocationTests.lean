import Pinwheel.Collective.AllocationSpill

/-! Both output polarities use the same guard. Allow one tick
of uncertainty per hit. No gap is assumed after the last aperture. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}

def copy : Shape := ⟨{}, {enabled := 7}, true⟩

structure Tests (h : Execution bus p) (t m : Nat) (z : Stream) : Prop where
  core : ∀ j, j < m → z j → contact h (t+12*j+1)
  off : ∀ j, j < m → ¬z j → Silent h (t+12*j) (t+12*j+3)
  gap : ∀ j, j+1 < m → Silent h (t+12*j+3) (t+12*j+12)

structure Running (g : Shape) (h : Execution bus p) (t m c : Nat) (z : Stream)
    : Prop extends Tests h t m z where
  sense : g.sense = true
  armed : Waiting g h t (c+1)
  last : Alignment.Final h t

theorem Running.silent (a : Running g h t m c z) (room : j+1 < m) (no : ¬z j) :
    Silent h (t+12*j) (t+12*(j+1)) g.sense := by
  rw [a.sense]
  intro i lo hi
  by_cases early : i < t+12*j+3
  · exact a.off j (by omega) no i lo early
  exact a.gap j room i (by omega) (by omega)

theorem Running.trigger (a : Running g h t m c z) (lt : j < m) (yes : z j)
    (ready : Waiting g h (t+12*j) n) :
    ∃ d, d < 2 ∧ Waiting g h (t+12*j+d) n ∧ contact h (t+12*j+d) g.sense := by
  by_cases now : contact h (t+12*j) g.sense
  · exact ⟨0,by decide,ready,now⟩
  refine ⟨1,by decide,ready.silent (by omega) ?_,?_⟩
  · intro i lo hi
    rw [show i = t+12*j by omega]
    exact Bool.eq_false_iff.mpr now
  rw [a.sense]
  exact a.core j lt yes

theorem Running.ready (a : Running g h t m c z) (lt : j < m) (room : hits z j ≤ c) :
    Waiting g h (t+12*j) (c-hits z j+1) := by
  induction j
  · simpa [hits] using a.armed
  rename_i j ih
  have live := ih (by omega) (Nat.le_trans (more z (Nat.le_succ _)) room)
  by_cases on : z j
  · rw [hits,Pooling.bit,if_pos on] at room ⊢
    rw [show c-hits z j+1 = c-(hits z j+1)+2 by omega] at live
    obtain ⟨d,le,w,e⟩ := a.trigger (by omega) on live
    apply (w.hit e).1.silent (by omega)
    rw [a.sense]
    exact fun i lo hi => a.gap j lt i (by omega) (by omega)
  rw [hits,Pooling.bit,if_neg on,Nat.add_zero]
  exact live.silent (by omega) (a.silent lt on)

end Pinwheel.Collective.Allocation
