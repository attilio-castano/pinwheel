import Pinwheel.Collective.VotePrograms

/-! All times are in the clock of the party being indexed.
The receivers can see independent, time-varying offsets of up
to one clock on *each* public connection. The offer and vote
outputs may even see different delays. Private Y is aligned. -/
namespace Pinwheel.Collective.Compatibility.Vote

open Program.StreamingReady Comparison Pipeline Final
open Final.Group (high Safe Available safe)

structure Group (m a : Nat) where
  o : Fin m → Offer a
  n : Fin m → Need a
  r : Fin m → Voter a
  offerTap : Window.Taps 1 m
  voteTap : Window.Taps 1 m

def line (b : Group m a) (i : Fin m) (t : Nat) :=
  decide (∀ s, high (b.o s) (b.offerTap.clock i s t) 0 ∧
               high (b.r s) (b.voteTap.clock i s t) 1)

structure Launch (b : Group m a) (z : Profile m k) : Prop where
  some : 0 < k
  offers : ∀ i, ∃ l : Ledger (b.o i), Feed l true (z i)
  needs : ∀ i, ∃ l : Ledger (b.n i), Feed l false (z i)
  arm : ∀ i, Single (b.r i) 94 0
  post : ∀ i, vote.Blocked (b.r i) 93 (credit k) (final k+4)
  keep : ∀ i t, final k ≤ t → t < strobe k+4 → ((b.o i).input t).command ≠ 3
  wire : ∀ i t, 93 ≤ t → t ≤ strobe k →
    ((b.r i).input t).rawInputs = signal (line b i t) (openY (b.o i) (b.n i) t)

variable {a k m t h : Nat} {b : Group m a} {z : Profile m k}
variable {i s : Fin m} {j : Fin k}

theorem creditRange (pos : 0 < k) :
    final k+1 ≤ credit k+118 ∧ credit k ≤ final k+1 := by
  unfold credit final base
  omega

namespace Launch

variable (l : Launch b z)
include l

theorem offer (i : Fin m) : Data (b.o i) true (z i) :=
  (l.offers i).elim fun _ feed => (data feed rfl l.some).1

theorem need (i : Fin m) : Data (b.n i) false (z i) :=
  (l.needs i).elim fun _ feed => (data feed rfl l.some).1

theorem ready (i : Fin m) : Duplex (b.r i) 0 alarm vote 93 (credit k) (final k) :=
  ⟨l.arm i, rfl, rfl, rfl, rfl, rfl, rfl, l.post i, by have := creditRange l.some; omega⟩

theorem quiet (s : Fin m) (lo : 95 ≤ t) (hi : t ≤ final k+1) : high (b.r s) t 1 := by
  have early : final k ≤ credit k+vote.lead.val := by
    change final k ≤ credit k+118
    have := creditRange l.some
    omega
  rw [high, (l.ready s).quiet lo hi early]
  rfl

theorem center (i : Fin m) (j : Fin k) : line b i (body j+1) ↔ ¬Available z j := by
  let u := body j+1
  have offerAt (s : Fin m) := reads (l.offer s) j (b.offerTap.skew i s u)
  have silent (s : Fin m) : high (b.r s) (b.voteTap.clock i s u) 1 := by
    have := b.voteTap.skew i s u
    unfold Window.Near at this
    have uEq : u = 338+4*j.val+1 := rfl
    apply l.quiet
    · omega
    unfold final base
    omega
  change line b i u ↔ _
  simp [line, offerAt, silent, Available]

theorem freeEnd (s : Fin m) (a : Window.Near 1 (final k) t) : high (b.o s) t 0 := by
  have pos := l.some
  unfold Window.Near at a
  let j : Fin k := ⟨k-1, by omega⟩
  have last : t = body j+1+1+1 ∨ t = final k+0 ∨ t = final k+1 := by
    unfold final base at a ⊢; simp only [body, j]; omega
  unfold high
  rcases last with t₀ | t₀ | t₀
  · rw [t₀, ((l.offer s).slot j).2.2.2.1]
    rfl
  · rw [t₀, (tailO (l.offer s)).2 0 (by decide)]
    rfl
  rw [t₀, (tailO (l.offer s)).2 1 (by decide)]
  rfl

theorem after (s : Fin m) (lo : final k+121 ≤ t) (hi : t < strobe k+4) :
    ((b.o s).state t).pins = {} := by
  have send := l.offer s
  obtain ⟨_, cut⟩ := emitPulse send.next (cell := cover) rfl
  obtain ⟨idle, done⟩ := halts cut rfl
  by_cases eq : final k+121 = t
  · rw [← eq, (tailO send).2 121 (by decide)]
    rfl
  exact (idleAfter (h := b.o s) (t := final k+122) (f := t) (Or.inl done) idle
  (fun i a b => l.keep s i (by omega) (by omega)) (by omega)).1

theorem privateLine (i : Fin m) (lo : final k ≤ t) (hi : t ≤ strobe k) :
    openY (b.o i) (b.n i) t = decide (t ≠ strobe k) := by
  let j := t-final k
  have eq : t = final k+j := by unfold j; omega
  have small : j ≤ 122 := by unfold strobe at hi; omega
  have left : high (b.o i) t 2 := by
    unfold high
    by_cases le : j ≤ 121
    · rw [eq, (tailO (l.offer i)).2 j le]
      split <;> rfl
    rw [l.after i (by omega) (by omega)]
    rfl
  rw [openY, left, high, high, eq, (tailN (l.need i)).2 j (by omega)]
  by_cases late : j = 122 <;> simp [strobe, late, held]

theorem finish (i : Fin m) : alarm.matches ((b.r i).input (final k)).rawInputs := by
  have le := bound k
  have done : line b i (final k) := by
    apply decide_eq_true
    intro s
    have near := b.voteTap.skew i s (final k)
    refine ⟨l.freeEnd s (b.offerTap.skew i s _), l.quiet s ?_ near.1⟩
    unfold Window.Near at near
    omega
  rw [l.wire i _ (by omega) (by unfold strobe; omega)]
  change alert.guard.matches _ = _
  rw [(Final.inputs _ _).2.2.2, done, l.privateLine i (Nat.le_refl _) (by unfold strobe; omega)]
  simp [strobe]

theorem hit (i : Fin m) (lo : 93 ≤ t) (hi : t < final k) :
    alarm.matches ((b.r i).input t).rawInputs ↔
      ∃ j : Fin k, t = body j+1 ∧ z i j = .need ∧ ¬Available z j := by
  rw [l.wire i _ lo (by unfold strobe; omega)]
  change alert.guard.matches _ = _ ↔ _
  rw [(Final.inputs _ _).2.2.2, Bool.and_eq_true, sources (l.offer i) (l.need i) lo hi]
  constructor
  · rintro ⟨yes, j, rfl, need⟩
    exact ⟨j, rfl, need, (l.center i j).mp yes⟩
  rintro ⟨j, rfl, need, miss⟩
  exact ⟨(l.center i j).mpr miss, j, rfl, need⟩

theorem detects (i : Fin m) : ∃ h, Match (b.r i) alarm 93 h ∧
    ((Safe z i ∧ h = final k) ∨ (¬Safe z i ∧ h+3 ≤ final k)) := by
  have le := bound k
  obtain ⟨h, hi, seen⟩ := firstMatch (f := 93) (g := alarm) (q := b.r i) (by omega) (l.finish i)
  refine ⟨h, seen, ?_⟩
  by_cases eq : h = final k
  · refine Or.inl ⟨?_, eq⟩
    intro j need
    by_cases ok : Available z j
    · exact ok
    have before : body j+1 < final k := by unfold body final base; omega
    have lo : 93 ≤ body j+1 := by unfold body; omega
    have yes := (l.hit i lo before).mpr ⟨j, rfl, need, ok⟩
    rw [seen.2.2 _ lo (by omega)] at yes
    contradiction
  obtain ⟨j, rfl, need, miss⟩ := (l.hit i seen.1 (by omega)).mp seen.2.1
  exact Or.inr ⟨fun good => miss (good _ need), by unfold body final base; omega⟩

end Launch
end Pinwheel.Collective.Compatibility.Vote
