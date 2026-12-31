import Pinwheel.Collective.GuardFlight
import Pinwheel.Collective.HistogramMeter

/-! Consume a raw trace at any representable stride. Leave a positive credit and keep the marker quiet. -/
namespace Pinwheel.Collective.Meter

open Cycle Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell)
open Histogram (marker Silent)

variable {a f t u n i j q : Nat} {p : Program} {h : Execution a p} {d : Profile}
variable {w : List Bool}

structure Start (d : Profile) (h : Execution a p) (f n : Nat) : Prop where
  row : p.fetch 0 = some d.instruction
  halt : p.fetch 1 = some .halt
  cmd : (h.input f).command = 3
  allow : (h.state f).canStart (h.input f)
  count : (h.input f).startCount.toNat = n

def Reads (d : Profile) (h : Execution a p) (t : Nat) (w : List Bool) :=
  ∀ i (hi : i < w.length), d.matchAt h (t+i) = w[i]

theorem consume (pos : 0 < n) (seen : Reads d h t w)
    (now : d.Live h t q (hits d.stride q w+n)) :
    d.Live h (t+w.length) (act d.stride w q) n ∧ Silent h (t+2) (t+w.length+2) := by
  induction w generalizing t q
  · simp [hits] at now
    exact ⟨now,fun _ lo hi => False.elim (Nat.not_lt.mpr lo hi)⟩
  rename_i b w ih
  have head : d.matchAt h t = b := seen 0 (by simp)
  have tail : Reads d h (t+1) w := by
    intro i hi
    rw [show t+1+i = t+(i+1) by omega]
    exact seen (i+1) (by simpa using hi)
  subst b
  rw [hits,Nat.add_assoc] at now
  have active : d.Live h (t+1) (tick d.stride q (d.matchAt h t))
      (hits d.stride (tick d.stride q (d.matchAt h t)) w+n) :=
    ⟨Profile.advance (by omega) now.1,stays now.1 (by omega) now.2⟩
  obtain ⟨finish,off⟩ := ih tail active
  rw [cons,List.length_cons,show t+(w.length+1) = t+1+w.length by omega]
  refine ⟨finish,Histogram.Silent.join ?_ off⟩
  intro j lo hi
  rw [show j=t+2 by omega,marker,now.1.2.2.2.2.2]
  split <;> simp [held]

theorem Start.atData (cfg : Start d h f n) (pos : 0 < n)
    (lo : f+d.gap ≤ t) (before : ∀ i, f+d.gap ≤ i → i < t → d.matchAt h i = false) :
    d.Live h t 0 n := by
  exact (Profile.start cfg.row cfg.cmd cfg.allow cfg.count pos).wait pos lo before

theorem drain (now : d.Live h u 0 n) (pos : 0 < n) (gap : d.gap = 2)
    (after : ∀ i, u ≤ i → d.matchAt h i) (row : p.fetch 1 = some .halt) :
    Fell h (u+d.stride*n) := by
  cases n
  · omega
  rename_i k
  have end' := now.drain (fun i lo _ => after i lo) row
  rw [Profile.wake,gap,Nat.add_sub_cancel] at end'
  rw [Nat.mul_succ,← Nat.add_assoc]
  exact end'

theorem Start.pay (cfg : Start d h f (hits d.stride 0 w+n)) (pos : 0 < n)
    (gap : d.gap = 2) (lo : f+2 ≤ t) (before : ∀ i, f+2 ≤ i → i < t → d.matchAt h i = false)
    (during : Reads d h t w) (reset : act d.stride w 0 = 0)
    (after : ∀ i, t+w.length ≤ i → d.matchAt h i) :
    Fell h (t+w.length+d.stride*n) := by
  have go := cfg.atData (by omega) (by rwa [gap] : f+d.gap ≤ t) (by rwa [gap])
  have live := (consume pos during go).1
  rw [reset] at live
  exact drain live pos gap after cfg.halt

end Pinwheel.Collective.Meter
