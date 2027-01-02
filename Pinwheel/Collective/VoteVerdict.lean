import Pinwheel.Collective.VoteWire

/-! Each party's cell either starts voting early enough to
be seen by everybody or late enough to be seen by nobody.
All voters capture the verdict at the *same local time*. -/
namespace Pinwheel.Collective.Compatibility.Vote

open Program.StreamingReady Comparison Pipeline Final
open Final.Group (high Safe Available safe)

variable {a k m t h : Nat} {b : Group m a} {z : Profile m k}
variable {i s : Fin m} {j : Fin k}

def Returns (r : Voter a) (k : Nat) (y : Bool) :=
  (r.state (strobe k+2)).rxEvent = [y] ∧
  (r.state (strobe k+3)).rx.Contents [bit y] ∧
  Done r (strobe k+4)

namespace Launch

variable (l : Launch b z)
include l

theorem sampleAt (i : Fin m) (lo : final k ≤ h) (hi : h ≤ strobe k) :
    Match (b.r i) vote.guard h (strobe k) := by
  have le := bound k
  have key (t) (lower : final k ≤ t) (upper : t ≤ strobe k) :
      vote.guard.matches ((b.r i).input t).rawInputs = decide (t = strobe k) := by
    rw [l.wire i _ (by omega) upper]
    change lowY.matches _ = _
    rw [(Final.inputs _ _).2.2.1, l.privateLine i lower upper]
    simp
  refine ⟨hi, ?_, ?_⟩
  · rw [key _ (by omega) (Nat.le_refl _)]
    simp
  intro t a b
  rw [key _ (by omega) (by omega)]
  exact decide_eq_false (by omega)

theorem ballot (i : Fin m) :
    Returns (b.r i) k (line b i (strobe k)) ∧
    ∃ u, u ≤ strobe k ∧ ((Safe z i ∧ u = strobe k) ∨ (¬Safe z i ∧ u+3 ≤ strobe k)) ∧
      ∀ t, 95 ≤ t → t < strobe k+4 →
        ((b.r i).state t).pins = if u+2 ≤ t then sink 2 else {} := by
  obtain ⟨h, yes, bounds⟩ := l.detects i
  have limits : final k ≤ start h k ∧ start h k ≤ strobe k ∧
      ((Safe z i ∧ start h k = strobe k) ∨ (¬Safe z i ∧ start h k+3 ≤ strobe k)) := by
    have credit := creditRange l.some
    unfold start strobe
    rcases bounds with ⟨a, rfl⟩ | ⟨a, lt⟩
    · exact ⟨by omega, by omega, Or.inl ⟨a, by omega⟩⟩
    exact ⟨by omega, by omega, Or.inr ⟨a, by omega⟩⟩
  have last : h ≤ final k := by rcases bounds with a | a <;> omega
  obtain ⟨pre, ready⟩ := (l.ready i).trigger yes last
  have served := Sensor.run ready rfl (l.sampleAt i limits.1 limits.2.1)
  refine ⟨?_, start h k, limits.2.1, limits.2.2, ?_⟩
  · have got := served.records rfl
    rw [l.wire i _ (by have := bound k; omega) (Nat.le_refl _), (Final.inputs _ _).1] at got
    exact ⟨got.1, got.2, (halts served.fetch rfl).2⟩
  intro t lo hi
  split
  · rename_i on
    exact served.before t on hi
  have late : t ≤ start h k+1 := by omega
  exact pre t lo late

theorem voteAt (s : Fin m) (near : Window.Near 1 (strobe k) t) :
    high (b.r s) t 1 ↔ Safe z s := by
  have le := bound k
  have shift : strobe k = final k + 122 := rfl
  unfold Window.Near at near
  obtain ⟨_, u, hi, case, drive⟩ := l.ballot s
  rw [high, drive t (by omega) (by omega)]
  rcases case with ⟨yes, rfl⟩ | ⟨no, early⟩
  · rw [if_neg (by omega)]
    exact iff_of_true rfl yes
  rw [if_pos (by omega)]
  exact iff_of_false (by decide) no

theorem verdict (i : Fin m) : line b i (strobe k) ↔ Good z := by
  have off (s : Fin m) : high (b.o s) (b.offerTap.clock i s (strobe k)) 0 := by
    have near := b.offerTap.skew i s (strobe k)
    have eq : strobe k = final k+122 := rfl
    unfold Window.Near at near
    rw [high, l.after s (by omega) (by omega)]
    rfl
  have reports (s : Fin m) := l.voteAt s (b.voteTap.skew i s (strobe k))
  simp [line, off, reports, safe]

theorem complete :
    ∃ v : Bool, (v ↔ Good z) ∧ ∀ i, Returns (b.r i) k v ∧
      Done (b.o i) (final k+121) ∧ Done (b.n i) (strobe k+1) := by
  classical
  refine ⟨decide (Good z), decide_eq_true_iff, ?_⟩
  intro i
  have eq : line b i (strobe k) = decide (Good z) :=
    Bool.eq_iff_iff.mpr ((l.verdict i).trans decide_eq_true_iff.symm)
  exact ⟨eq ▸ (l.ballot i).1, (tailO (l.offer i)).1, (tailN (l.need i)).1⟩

def Aligned (b : Group m a) := ∀ i s t,
  b.offerTap.clock i s t = t ∧ b.voteTap.clock i s t = t

def Public (z : Profile m k) (t : Nat) :=
  (t < final k+2 ∧ ∀ j : Fin k, Window.Body 1 j t → ¬Available z j) ∨
  (Window.Near 1 (strobe k) t ∧ Good z)

omit l in
theorem alignedAt (sync : Aligned b) (i : Fin m) : line b i t ↔
    ∀ s, high (b.o s) t 0 ∧ high (b.r s) t 1 := by
  simp [line, (sync i _ _).1, (sync i _ _).2]

theorem alignedData (sync : Aligned b) (i : Fin m) (lo : 95 ≤ t) (hi : t < final k+2) :
    line b i t ↔ ∀ j : Fin k, Window.Body 1 j t → ¬Available z j := by
  rw [alignedAt sync]
  have q (s : Fin m) := l.quiet s lo (by omega : t ≤ final k+1)
  have atBody (s : Fin m) (j : Fin k) (p : Window.Body 1 j t) :
      high (b.o s) t 0 ↔ z s j ≠ .supply := by
    change body j ≤ t ∧ t ≤ body j+2 at p
    exact reads (l.offer s) j (by unfold Window.Near; omega)
  constructor
  · rintro all j p ⟨s, yes⟩
    exact (atBody s j p).mp (all s).1 yes
  intro offer s
  refine ⟨?_, q s⟩
  by_cases pre : t < 338
  · rw [high, (l.offer s).lead _ (by omega) pre]
    rfl
  by_cases after : final k ≤ t
  · exact l.freeEnd s (by unfold Window.Near; omega)
  obtain ⟨j, active | boundary⟩ := splitTime (Nat.le_of_not_lt pre) (Nat.lt_of_not_ge after)
  · have p : Window.Body 1 j t := by change body j ≤ t ∧ t ≤ body j+2; omega
    exact (atBody s j p).mpr fun yes => offer j p ⟨s, yes⟩
  rw [high, boundary, ((l.offer s).slot j).2.2.2.1]
  rfl

theorem alignedTail (sync : Aligned b) (i : Fin m)
    (lo : final k+2 ≤ t) (hi : t < strobe k+4) :
    line b i t ↔ Window.Near 1 (strobe k) t ∧ Good z := by
  rw [alignedAt sync]
  have shift : strobe k = final k+122 := rfl
  by_cases atVote : Window.Near 1 (strobe k) t
  · have p (s : Fin m) := l.voteAt s atVote
    have off (s : Fin m) : high (b.o s) t 0 := by
      unfold Window.Near at atVote
      rw [high, l.after s (by omega) hi]
      rfl
    simp [p, off, atVote, safe]
  refine iff_of_false ?_ (fun h => atVote h.1)
  intro all
  obtain ⟨o, a⟩ := all i
  unfold Window.Near at atVote
  by_cases before : t ≤ final k+120
  · let d := t-final k
    have bd : 2 ≤ d ∧ d ≤ 120 := by unfold d; omega
    rw [high, show t = final k+d by unfold d; omega, (tailO (l.offer i)).2 d (by omega),
      if_pos bd] at o
    contradiction
  obtain ⟨_, _, le, _, drive⟩ := l.ballot i
  rw [high, drive _ (by have := bound k; omega) hi, if_pos (by omega)] at a
  contradiction

/-- The mask hides the time of the first miss in the aligned case.
The data union and the final decision still appear on D. -/
theorem transcript (sync : Aligned b) (i : Fin m) (lo : 95 ≤ t) (hi : t < strobe k+4) :
    line b i t ↔ Public z t := by
  by_cases pre : t < final k+2
  · have no : ¬Window.Near 1 (strobe k) t := by unfold Window.Near strobe; omega
    simp only [Public, pre, no, true_and, false_and, or_false]
    exact l.alignedData sync i lo pre
  simp only [Public, pre, false_and, false_or]
  exact l.alignedTail sync i (Nat.le_of_not_lt pre) hi

end Launch

def elapsed (k : Nat) := credit k - 92 + 248 + 741
def cold (k : Nat) := 981 + elapsed k
def commands (k : Nat) := 21 + 2*chunks k

theorem clocks (k : Nat) : cold k = max 2218 (2099+4*k) := by
  unfold cold elapsed credit final base
  omega

theorem post (k : Nat) :
    3+245 ≤ credit k-92 ∧
    strobe k+7 ≤ credit k-92+248+90 ∧
    credit k-92+248+248+248+245 = elapsed k := by
  unfold elapsed strobe credit
  omega

theorem drainSenders {n : Nat} (valid : n < chunks k) :
    max (strobe k+4) (beginTX n+248) + 245 ≤ elapsed k := by
  unfold chunks at valid
  unfold beginTX elapsed strobe credit final base
  split <;> omega

theorem crossover (k : Nat) : cold k < 5*k+1 ↔ 2099 ≤ k := by
  rw [clocks]
  omega

theorem win {d : Nat} {u : Blackboard.Plan 31 (Local k)} (wide : 2099 ≤ k)
    (ok : u.Correct Good) (room : Blackboard.Plan.fits 1 u d) : cold k < d := by
  exact Nat.lt_of_lt_of_le ((crossover k).mpr wide) (Final.serial (by omega) ok room)

theorem staggered :
    cold 4096+1 = 18484 ∧ 31*commands 4096 = 4619 ∧ 93*18484 = 1719012 ∧
    18484 < 5*4096+1 := by decide +kernel

end Pinwheel.Collective.Compatibility.Vote
