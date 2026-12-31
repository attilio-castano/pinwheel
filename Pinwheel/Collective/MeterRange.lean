import Pinwheel.Collective.MeterStream

/-! A bounded carry into a sustained match can shift the final report within its own stride. -/
namespace Pinwheel.Collective.Meter

open Cycle Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell)
open Histogram (marker Silent)

variable {a f t u n i j q : Nat} {p : Program} {h : Execution a p} {d : Profile}
variable {w : List Bool}

theorem fromFirst (now : d.Live h f 0 n) (pos : 0 < n) (gap : d.gap = 2)
    (first : Match h d.guard f t) (rest : ∀ i, t+d.stride ≤ i → d.matchAt h i)
    (row : p.fetch 1 = some .halt) : Fell h (t+d.stride*n) := by
  cases n
  · omega
  rename_i n
  cases n
  · have close := (now.finish first row).1
    simpa [Profile.wake,gap] using close
  rename_i n
  rw [Nat.mul_succ,show t+(d.stride*(n+1)+d.stride)=t+d.stride+d.stride*(n+1) by omega]
  exact drain (now.next (by omega) first) (by omega) gap rest row

theorem later (now : d.Live h t q n) (pos : 0 < n) (gap : d.gap = 2)
    (offset : q ≤ j) (cap : j < d.stride) (after : ∀ i, t+j ≤ i → d.matchAt h i)
    (row : p.fetch 1 = some .halt) :
    ∃ r, q ≤ r ∧ r ≤ j ∧ Fell h (t+d.stride*n+r) := by
  have active := now.until pos (Nat.le_refl _)
  rw [Nat.sub_self] at active
  obtain ⟨i,hi,first⟩ := Profile.byTime (d := d) (by omega : t+q ≤ t+j) (after _ (Nat.le_refl _))
  have lo := first.1
  refine ⟨i-t,by omega,by omega,?_⟩
  rw [show t+d.stride*n+(i-t) = i+d.stride*n by omega]
  exact fromFirst active pos gap first (fun _ _ => after _ (by omega)) row

theorem Start.range (cfg : Start d h f (hits d.stride 0 w+n)) (pos : 0 < n)
    (gap : d.gap = 2) (lo : f+2 ≤ t) (before : ∀ i, f+2 ≤ i → i < t → d.matchAt h i = false)
    (during : Reads d h t w) (offset : act d.stride w 0 ≤ j) (cap : j < d.stride)
    (after : ∀ i, t+w.length+j ≤ i → d.matchAt h i) :
    ∃ r, r ≤ j ∧ Fell h (t+w.length+d.stride*n+r) := by
  have go := cfg.atData (by omega) (by rwa [gap] : f+d.gap ≤ t) (by rwa [gap])
  obtain ⟨r,_,le,done⟩ := later (consume pos during go).1 pos gap offset cap after cfg.halt
  exact ⟨r,le,done⟩

end Pinwheel.Collective.Meter
