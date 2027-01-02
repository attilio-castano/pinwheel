import Pinwheel.Collective.DrainProfile
import Pinwheel.Collective.DrainKey
import Pinwheel.Collective.WeightClock

/-! With X low after the last symbol the pair completes at two
precise times. No tap or read instruction is needed. -/
namespace Pinwheel.Collective.Feedback.Drain

open Cycle Program.StreamingReady Pipeline PairClock Weight

structure Config (p d : Program) : Prop where
  cRow : p.fetch 2 = some .halt
  eRow : d.fetch 2 = some .halt
  cIdle : p.idle = drain true
  eIdle : d.idle = drain false

structure Clear {a : Nat} {p d : Program} (h : Pair a p d) (t k : Nat) : Prop where
  zero : ∀ i, i < k → Wired h (t+i) false
  quiet : ∀ i, t ≤ i → i < t+k →
    (h.left.input i).command ≠ 3 ∧ (h.right.input i).command ≠ 3

structure Coupled {a : Nat} {p d : Program} (h : Pair a p d) (t : Nat) (s : State) : Prop where
  left : Tracks p c (h.left.state (t+2)) s.joint.qc s.left
  right : Tracks d e (h.right.state (t+2)) s.joint.qe s.right
  u : (h.left.state t).pins = drain s.joint.u
  v : (h.right.state t).pins = drain s.joint.v
  nextU : (h.left.state (t+1)).pins = drain s.joint.nextU
  nextV : (h.right.state (t+1)).pins = drain s.joint.nextV

def Stops {a : Nat} {p : Program} (h : Execution a p) (t k : Nat) :=
  (∀ i, t ≤ i → i ≤ t+k → (h.state i).phase.busy) ∧ Fell h (t+k)

def Observed {a : Nat} {p d : Program} (h : Pair a p d) (t x y : Nat) :=
  Stops h.left t x ∧ Stops h.right t y

variable {a t k m l r x y : Nat} {p d : Program} {h : Pair a p d} {s : State} {w : List Bool}

theorem Stops.unique {u : Execution a p} (a₁ : Stops u t x) (a₂ : Stops u t y) : x = y := by
  by_cases ne : x = y
  · exact ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := a₂.1 (t+x+1) (by omega) (by omega)
    simp [a₁.2.2,Phase.busy] at this
  have := a₁.1 (t+y+1) (by omega) (by omega)
  simp [a₂.2.2,Phase.busy] at this

theorem Observed.unique (a₁ : Observed h t x y) (a₂ : Observed h t l r) :
    x = l ∧ y = r := by
  exact ⟨a₁.1.unique a₂.1,a₁.2.unique a₂.2⟩

theorem enter {j : Joint} (ok : Balance h t j l r) (pl : 0 < l) (pr : 0 < r) :
    Coupled h t ⟨j,l,r⟩ := by
  refine ⟨?_,?_,ok.u,ok.v,ok.nextU,ok.nextV⟩
  · simpa [Tracks,pl] using And.intro ok.left ok.pcC
  simpa [Tracks,pr] using And.intro ok.right ok.pcE

private theorem cMatch : ∀ z, c.guard.matches (pack false z) = !z := by
  decide +kernel

private theorem eMatch : ∀ z, e.guard.matches (pack false z) = z := by
  decide +kernel

theorem Coupled.step (cfg : Config p d) (ok : Coupled h t s) (line : Wired h t false)
    (quiet : (h.left.input (t+2)).command ≠ 3 ∧ (h.right.input (t+2)).command ≠ 3) :
    Coupled h (t+1) (next s) := by
  have u := ok.left.step cfg.cRow quiet.1
  have v := ok.right.step cfg.eRow quiet.2
  rw [Profile.matchAt,line.1,ok.v,resolve,cMatch] at u
  rw [Profile.matchAt,line.2,ok.u,resolve,eMatch] at v
  exact ⟨u,v,ok.nextU,ok.nextV,ok.left.pins cfg.cIdle,ok.right.pins cfg.eIdle⟩

theorem Coupled.reach (cfg : Config p d) (ok : Coupled h t s) (line : Clear h t k)
    (le : m+2 ≤ k) : Coupled h (t+m) (after s m) := by
  induction m
  · exact ok
  rename_i m ih
  exact (ih (by omega)).step cfg (line.zero m (by omega)) (line.quiet (t+m+2) (by omega) (by omega))

theorem measure (cfg : Config p d) (ok : Coupled h t s) (line : Clear h t k)
    (pred : both s x y) (lim : max x y ≤ k) : Observed h t x y := by
  obtain ⟨lx,ly,⟨lc,qc⟩,⟨re,qe⟩⟩ := pred
  have u := (ok.reach cfg line (m := x-2) (by omega)).left
  have v := (ok.reach cfg line (m := y-2) (by omega)).right
  rw [lc,qc,show t+(x-2)+2 = t+x by omega] at u
  rw [re,qe,show t+(y-2)+2 = t+y by omega] at v
  have dx := (Fetch.done (h := h.left) (t := t+x) u cfg.cRow).1
  have dy := (Fetch.done (h := h.right) (t := t+y) v cfg.eRow).1
  refine ⟨⟨?_,dx⟩,⟨?_,dy⟩⟩
  · intro i a b
    exact dx.priorBusy (fun j e f => (line.quiet j (by omega) (by omega)).1) b
  intro i a b
  exact dy.priorBusy (fun j e f => (line.quiet j (by omega) (by omega)).2) b

theorem budget (ok : Correct) (i : Row) (u : l ≤ x) (v : r ≤ y) :
    max (time i l r).1 (time i l r).2 ≤ max (6*x+5) (12*y+10) := by
  have small := (ok i).1
  unfold Curve.Small at small
  simp only [time,Curve.dc,Curve.de,Curve.offset]
  split <;> first | omega | split <;> omega

theorem ready (left : PairClock.Armed c h.left t 0) (right : PairClock.Armed e h.right t 0)
    (go : Wired h t true) (line : Symbols h (t+4) w)
    (cl : (h.left.state (t+2)).remaining.toNat = charge false first w + l)
    (er : (h.right.state (t+2)).remaining.toNat = charge true first w + r)
    (pl : 0 < l) (pr : 0 < r) :
    Coupled h (t+4+4*w.length) ⟨run first w,l,r⟩ := by
  have ok := startBalance left right go
  rw [cl,er] at ok
  exact enter (ok.stream line pl pr).1 pl pr

def Answer (h : Pair a p d) (t : Nat) (box : Lookup) (xs : List Row) (i : Row) (l r : Nat) :=
  Observed h t (time i l r).1 (time i l r).2 ∧
    ∀ x y, Observed h t x y → decode box xs x y = some (i,l,r)

/-- Stop after any data word, even one without a terminal probe.
A bound on the two residual credits suffices to set the deadline. -/
theorem readout {box : Lookup} {xs : List Row} {i : Row} (ok : Correct) (table : Fits box)
    (sep : Separate xs) (cfg : Config p d) (cut : Coupled h t ⟨Index.entry i.val,l,r⟩)
    (idle : Clear h t k) (limit : max (time i l r).1 (time i l r).2 ≤ k)
    (mem : i ∈ xs) (pl : 0 < l) (pr : 0 < r) : Answer h t box xs i l r := by
  have edges := measure cfg cut idle (predicts ok i pl pr) limit
  refine ⟨edges,?_⟩
  intro u v obs
  obtain ⟨rfl,rfl⟩ := obs.unique edges
  exact decode_time ok table sep mem pl pr

theorem closed {i : Row} {box : Lookup} (ok : Correct) (table : Fits box) (cfg : Config p d)
    (left : PairClock.Armed c h.left t 0) (right : PairClock.Armed e h.right t 0)
    (go : Wired h t true) (line : Symbols h (t+4) w)
    (cl : (h.left.state (t+2)).remaining.toNat = charge false first w + l)
    (er : (h.right.state (t+2)).remaining.toNat = charge true first w + r)
    (pl : 0 < l) (pr : 0 < r)
    (endState : run first w = Index.entry i.val) (mem : i ∈ full)
    (idle : Clear h (t+4+4*w.length) k) (limit : max (time i l r).1 (time i l r).2 ≤ k) :
    Answer h (t+4+4*w.length) box full i l r := by
  have cut := ready left right go line cl er pl pr
  rw [endState] at cut
  exact readout ok table panel.1 cfg cut idle limit mem pl pr

end Pinwheel.Collective.Feedback.Drain
