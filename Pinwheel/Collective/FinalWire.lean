import Pinwheel.Collective.FinalTiming

/-! A coupled proof from two TX ledgers and the initial fetches
to an actual RX word on each party. No choice of internal detector
events, trigger times or answer samples is supplied to the theorem. -/
namespace Pinwheel.Collective.Compatibility.Final.Group

open Program.StreamingReady Comparison Pipeline

variable {a k m t : Nat} {b : Group m a} {z : Profile m k} {i : Fin m} {j : Fin k}

/-- No early data or missed refills. Commands can vary, provided
the two latch-sensitive cores are not restarted before the deadline. -/
structure Launch (b : Group m a) (z : Profile m k) : Prop extends b.Wired where
  some : 0 < k
  supply : ∀ i, ∃ log : Ledger (b.o i), Feed log true (z i)
  demand : ∀ i, ∃ log : Ledger (b.n i), Feed log false (z i)
  detector : ∀ i, Single (b.d i) 91 0
  reader : ∀ i, Single (b.r i) 91 0
  keep : ∀ i, still (b.n i) k ∧ still (b.d i) k

def Available (z : Profile m k) (j : Fin k) := ∃ i, z i j = .supply

def Safe (z : Profile m k) (i : Fin m) := ∀ j, z i j = .need → Available z j

theorem safe : Good z ↔ ∀ i, Safe z i :=
  ⟨fun ok i j need => ok j ⟨i, need⟩, fun yes j ⟨i, need⟩ => yes i j need⟩

theorem Launch.sentO (l : Launch b z) (i : Fin m) : Sent (b.o i) true (z i) :=
  (l.supply i).elim fun _ fed => offers fed l.some

theorem Launch.sentN (l : Launch b z) (i : Fin m) : Sent (b.n i) false (z i) :=
  (l.demand i).elim fun _ fed => needs fed l.some

variable (l : Launch b z)
include l

theorem Launch.armed (i : Fin m) : alert.Waiting ((b.d i).state 100) 3 := by
  apply armA (l.detector i)
  rw [l.detect, (inputs _ _).2.2.1, high, (l.sentN i).lead 94 (by decide) (by decide)]
  rfl

theorem Launch.slot (lo : body j ≤ t) (hi : t < body j+3) :
    b.line t ↔ ¬Available z j := by
  have endAt : t < final k := by unfold body at hi; unfold final base; omega
  have start : 98 ≤ t := by unfold body at lo; omega
  have drivers (i : Fin m) :
      high (b.o i) t 0 ∧ high (b.n i) t 1 ↔ z i j ≠ .supply := by
    unfold high
    rw [(l.sentO i).slot j t lo hi, (l.sentN i).second start endAt]
    cases z i j <;> decide
  simp [line, drivers, Available]

theorem Launch.test (i : Fin m) (lo : body j ≤ t) (hi : t < body j+3) :
    alert.guard.matches ((b.d i).input t).rawInputs ↔ z i j = .need ∧ ¬Available z j := by
  rw [l.detect, (inputs _ _).2.2.2, Bool.and_eq_true, l.slot lo hi, high,
    (l.sentN i).slot j t lo hi, and_comm]
  have eq : ∀ u, (!((levelAt false u).enabled.getLsbD 0)) = true ↔ u = .need := by
    intro u
    cases u <;> decide
  rw [eq]

theorem Launch.terminal (i : Fin m) :
    alert.guard.matches ((b.d i).input (final k)).rawInputs := by
  have released : b.line (final k) := by
    apply decide_eq_true
    intro j
    unfold high
    have idle : ((b.o j).state (final k)).pins = {} := (strobe (l.sentO j)).1 0 (by decide)
    rw [idle, (quiet (l.sentN j)).2.1]
    exact ⟨rfl, rfl⟩
  rw [l.detect, (inputs _ _).2.2.2, released, high, (quiet (l.sentN i)).2.1]
  rfl

theorem Launch.clean (ok : Safe z i) : Match (b.d i) alert.guard 98 (final k) := by
  have low := bound k
  refine ⟨by omega, l.terminal i, ?_⟩
  intro t lo hi
  by_cases early : t < 338
  · rw [l.detect, (inputs _ _).2.2.2, high, (l.sentN i).lead t (by omega) early]
    exact Bool.and_false _
  obtain ⟨j, ⟨u,v⟩ | rfl⟩ := splitTime (by omega) hi
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨req, missing⟩ := (l.test i u v).mp yes
    exact missing (ok _ req)
  rw [l.detect, (inputs _ _).2.2.2, high, (l.sentN i).boundary]
  exact Bool.and_false _

omit l in
private theorem first {p : Program} {h : Execution a p} {g : Guard} {f : Nat}
    (lo : f ≤ t) (atTime : g.matches (h.input t).rawInputs) :
    ∃ s ≤ t, Match h g f s := by
  induction t using Nat.strongRecOn
  rename_i t ih
  by_cases earlier : ∃ j, f ≤ j ∧ j < t ∧ g.matches (h.input j).rawInputs
  · obtain ⟨j, l₁, l₂, hit⟩ := earlier
    obtain ⟨s, le, ok⟩ := ih j l₂ l₁ hit
    exact ⟨s, by omega, ok⟩
  refine ⟨t, Nat.le_refl _, lo, atTime, ?_⟩
  exact fun j x y => Bool.eq_false_iff.mpr fun e => earlier ⟨j, x, y, e⟩

theorem Launch.uncovered (bad : ¬Safe z i) :
    ∃ s, s+4 ≤ final k ∧ Match (b.d i) alert.guard 98 s := by
  obtain ⟨j, miss⟩ := Classical.not_forall.mp bad
  have evidence : z i j = .need ∧ ¬Available z j := by grind
  have seen := (l.test i (Nat.le_refl (body j)) (by omega)).mpr evidence
  obtain ⟨s, le, hit⟩ := first (f := 98) (by unfold body; omega) seen
  refine ⟨s, ?_, hit⟩
  unfold body at le
  unfold final base
  omega

omit l

instance (z : Profile m k) (i : Fin m) : Decidable (Safe z i) := by
  unfold Safe Available
  infer_instance

def pollTime (z : Profile m k) (i : Fin m) := if Safe z i then final k+4 else final k

include l

theorem Launch.trigger (i : Fin m) :
    (∃ t ≤ final k, Done (b.d i) (t+4)) ∧ Match (b.n i) lowX (final k) (pollTime z i) := by
  have low := bound k
  have test (j : Nat) : lowX.matches ((b.n i).input j).rawInputs =
      ((b.d i).state j).pins.enabled.getLsbD 0 := by
    rw [l.poll, (inputs _ _).2.1, high, Bool.not_not]
  unfold pollTime
  split
  · rename_i ok
    obtain ⟨done, out⟩ := remember (l.armed i) (l.clean ok) (l.keep i).2
    refine ⟨⟨_, Nat.le_refl _, done⟩, by omega, ?_, ?_⟩
    · rw [test, out _ (by omega) (by unfold stop; omega), if_pos (by omega)]
      rfl
    intro t lo hi
    rw [test, out _ (by omega) (by unfold stop; omega), if_neg (by omega)]
    rfl
  rename_i bad
  obtain ⟨s, le, hit⟩ := l.uncovered bad
  obtain ⟨done, out⟩ := remember (l.armed i) hit (l.keep i).2
  refine ⟨⟨s, by omega, done⟩, Nat.le_refl _, ?_, fun j x y => by omega⟩
  rw [test, out _ (by omega) (by unfold stop; omega), if_pos le]
  rfl

theorem Launch.vote (j : Nat) (hi : j < 12) (i : Fin m) :
    high (b.o i) (final k+j) 0 ∧ high (b.n i) (final k+j) 1 ↔
    j ≠ 10 ∧ (j = 6 → Safe z i) := by
  have tx := (response (l.sentN i) (l.trigger i).2 (l.keep i).1).2 (final k+j)
    (by omega) (by unfold stop; omega)
  unfold high
  rw [(strobe (l.sentO i)).1 j hi, tx]
  by_cases last : j = 10
  · subst j; simp [mask, held]
  by_cases answer : j = 6
  · subst j
    by_cases ok : Safe z i <;> simp [mask, sink, pollTime, ok]
  simp [mask, last, answer, show final k+j ≠ pollTime z i+6 by unfold pollTime; split <;> omega]

theorem Launch.closing (one : Fin m) (j : Nat) (hi : j < 12) :
    b.line (final k+j) ↔ j ≠ 10 ∧ (j = 6 → Good z) := by
  simp only [line, decide_eq_true_eq, l.vote j hi, safe]
  exact ⟨fun h => ⟨(h one).1, fun e i => (h i).2 e⟩, fun h i => ⟨h.1, fun e => h.2 e i⟩⟩

theorem Launch.decision : b.line (sample k) ↔ Good z := by
  simp only [sample, line, decide_eq_true_eq, l.vote 6 (by decide), safe]
  simp

/-- The public transcript during a transfer. Supply at a body,
the final answer, and otherwise fixed levels. -/
def Visible (z : Profile m k) (t : Nat) :=
  (∃ j : Fin k, body j ≤ t ∧ t < body j+3 ∧ ¬Available z j) ∨
  (final k ≤ t ∧ t ≠ final k+10 ∧ (t = sample k → Good z))

theorem Launch.wave (one : Fin m) (lo : 94 ≤ t) (hi : t < stop k) :
    b.line t ↔ Visible z t := by
  have none (j : Fin k) : body j+4 ≤ final k := by unfold body final base; omega
  have blocked : ∀ t, ((b.o one).state t).pins = held → ¬b.line t := by
    intro t pin on
    have yes := (of_decide_eq_true on one).1
    simp [high, pin, held] at yes
  by_cases after : final k ≤ t
  · have tail := l.closing one (t-final k) (by unfold stop at hi; omega)
    rw [show final k + (t-final k) = t by omega] at tail
    have falseBody : ¬∃ j : Fin k, body j ≤ t ∧ t < body j+3 ∧ ¬Available z j := by
      rintro ⟨j, _, bad, _⟩
      have := none j
      omega
    simp only [Visible, falseBody, false_or, after, true_and, tail, sample]
    grind
  simp only [Visible, after, false_and, or_false]
  constructor
  · intro high
    have active : 338 ≤ t := Nat.le_of_not_lt fun e => blocked _ ((l.sentO one).lead _ lo e) high
    obtain ⟨j, ⟨a, b⟩ | rfl⟩ := splitTime active (Nat.lt_of_not_ge after)
    · exact ⟨j, a, b, (l.slot a b).mp high⟩
    exact False.elim (blocked _ ((l.sentO one).boundary j) high)
  rintro ⟨j, a, b, no⟩
  exact (l.slot a b).mpr no

theorem Launch.complete (i : Fin m) :
    (b.line (sample k) ↔ Good z) ∧ Reports (b.r i) k (b.line (sample k)) ∧
    Done (b.o i) (final k+11) ∧
    (∃ t ≤ final k, Done (b.d i) (t+4)) ∧
    Done (b.n i) (pollTime z i+7) ∧ pollTime z i+8 ≤ stop k := by
  have t := l.trigger i
  refine ⟨l.decision, report l.toWired (l.sentO i) (l.reader i),
    (strobe (l.sentO i)).2, t.1, (response (l.sentN i) t.2 (l.keep i).1).1, ?_⟩
  unfold pollTime stop
  split <;> omega

/-- The choice of supplier and which demands were covered can
vary, as long as the union and the answer stay the same. -/
theorem Launch.same {other : Group m a} {x : Profile m k} (l' : Launch other x)
    (one : Fin m) (unions : ∀ j, Available z j ↔ Available x j)
    (equal : Good z ↔ Good x) (lo : 94 ≤ t) (hi : t < stop k) :
    b.line t = other.line t := by
  rw [Bool.eq_iff_iff, l.wave one lo hi, l'.wave one lo hi]
  simp only [Visible, unions, equal]

/-- Conversely the wire exposes both. Reading one bit at each
host is not a confidentiality guarantee for the supply union. -/
theorem Launch.equalTrace {other : Group m a} {x : Profile m k} (l' : Launch other x)
    (one : Fin m) :
    (∀ t, 94 ≤ t → t < stop k → b.line t = other.line t) ↔
    (∀ j, Available z j ↔ Available x j) ∧ (Good z ↔ Good x) := by
  refine ⟨?_, fun ⟨union, eq⟩ _ low hi => l.same l' one union eq low hi⟩
  intro eq
  constructor
  · intro j
    have hit : body j < body j+3 := by omega
    have same := eq (body j) (by unfold body; omega)
      (by unfold body stop final base; omega)
    rw [Bool.eq_iff_iff, l.slot (Nat.le_refl _) hit, l'.slot (Nat.le_refl _) hit] at same
    grind
  have low := bound k
  rw [← l.decision, ← l'.decision, eq (sample k) (by unfold sample; omega)
    (by unfold sample stop; omega)]

end Pinwheel.Collective.Compatibility.Final.Group
