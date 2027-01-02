import Pinwheel.Collective.SinkPulse

/-! From the fetch after START to an empty feedback line. -/
namespace Pinwheel.Collective.Sink

open Program.StreamingReady Pipeline Cycle

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor} {b : Bool}

structure Start (d : Profile) (h : Execution a p) (f n : Nat) : Prop where
  row : p.fetch 0 = some (cell d)
  fetch : (h.state (f+1)).phase = .fetch
  first : (h.state (f+1)).pc = 0
  load : (h.state (f+1)).remaining.toNat = n
  zero : (h.state (f+1)).countdown = 0
  free : (h.state f).pins = {}
  still : (h.state (f+1)).pins = {}

theorem Start.enter (s : Start d h f n) (pos : 0 < n) :
    On d h f (arc d (d.lo.val+2)) n := by
  have nz : (h.state (f+1)).remaining ≠ 0#16 := by
    intro e
    have t := s.load
    simp [e] at t
    omega
  constructor
  · rw [ticking h (by simp [s.fetch,Phase.busy])]
    simp [Profile.liveWith,arc,clock,engine,s.fetch,s.first,s.row,cell,Profile.instructionWith,
      nz,s.load,s.zero,Profile.stride,Profile.stage,Profile.down,Profile.releases,
      Program.Streaming.Cell.basePins]
    omega
  · rw [ticking h (by simp [s.fetch,Phase.busy])]
    simp [clock,engine,s.fetch,s.first,s.row,cell,Profile.instructionWith,nz]
  · simpa [arc,Profile.releases,pin,show ¬ d.lo.val+2 ≤ d.lo.val by omega] using s.free
  · simpa [arc,Profile.releases,pin] using s.still

theorem linger (on : On d h f idle n) (le : f ≤ t)
    (miss : ∀ i, f ≤ i → i < t → d.matchAt h i = false) :
    On d h t idle n := by
  induction le
  · exact on
  · rename_i i le ih
    have s := ih (fun j lo hi => miss j lo (by omega))
    exact s.stay (by simp [idle]) (.inr (miss i le (by omega)))

theorem Start.blank (s : Start d h f n) (pos : 0 < n)
    (le : f+d.lo.val+4 ≤ t)
    (miss : ∀ i, f+d.lo.val+2 ≤ i → i < t → d.matchAt h i = false) :
    On d h t idle n := by
  have a := (s.enter pos).coast (i:=d.lo.val+2) (Nat.le_refl _) (.inl pos)
  rw [Nat.sub_self] at a
  apply linger (a.fade (miss _ (by omega) (by omega)) (miss _ (by omega) (by omega))) (by omega)
  exact fun i lo hi => miss i (by omega) hi

end Pinwheel.Collective.Sink
