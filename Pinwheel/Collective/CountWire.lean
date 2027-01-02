import Pinwheel.Collective.CountCell

/-! One wire shared by all owners. At minimum duration it carries
one or two released clocks followed by exactly four low clocks.
Extra low-phase clocks tolerate longer paths. -/
namespace Pinwheel.Collective.Duration

open Program.StreamingReady Comparison Pipeline

structure Group (r a : Nat) (d : Delay) (z : Pins) where
  node : Fin r → Node a d z
  log : ∀ i, Ledger (node i)
  tap : Fin r → Fin r → Nat → Nat
  causal : ∀ i s t, tap i s t ≤ t
  recent : ∀ i s t, t ≤ tap i s t + (d.val-1)
  prompt : ∀ i t, ∃ s, tap i s t = t

variable {z : Pins} {r a b n t endAt : Nat} {d : Delay} {g : Group r a d z} {c : Column r}

def Wired (g : Group r a d z) (b endAt : Nat) : Prop :=
  ∀ i t, b+d.val ≤ t → t < endAt →
    (guard.matches ((g.node i).input t).rawInputs ↔
      ∃ s, ((g.node s).state (g.tap i s t)).pins.enabled ≠ 0)

def CellStart (g : Group r a d z) (b n : Nat) (c : Column r) : Prop :=
  ∀ s, At d ((g.node s).state b) (n+1) ∧ Low d ((g.node s).state (b+1)) (n+1) (c s) d.val

def cutoff (d : Delay) (c : Column r) (b : Nat) := b + wait d.val c

theorem bounds (d : Delay) (c : Column r) (b : Nat) :
    b+d.val ≤ cutoff d c b ∧ b < cutoff d c b ∧ cutoff d c b ≤ b+d.val+2 := by
  unfold cutoff wait
  split <;> omega

private theorem zero (h : (all c) = false) : ∃ i, c i = false := by
  simpa [all] using h

theorem CellStart.before (init : CellStart g b n c)
    (wire : Wired g b endAt) (lt : t < endAt)
    (lo : b+d.val ≤ t) (hi : t < cutoff d c b) (i : Fin r) :
    guard.matches ((g.node i).input t).rawInputs = false := by
  rw [Bool.eq_false_iff, Ne, wire i t lo lt]
  rintro ⟨s, drive⟩
  have u := g.causal i s t
  have v := g.recent i s t
  have w := (bounds d c b).2.2
  by_cases eq : g.tap i s t = b
  · rw [eq, (init s).1.2.2.2.2] at drive
    exact drive rfl
  have high : all c := by
    unfold cutoff wait at hi
    split at hi <;> first | assumption | omega
  have bit : c s := of_decide_eq_true high s
  obtain ⟨⟨_, _, _, _, _, pin⟩, _⟩ := during (init s).2 (i := g.tap i s t) (by omega) (by omega)
  rw [pin, bit] at drive
  exact drive rfl

theorem CellStart.first (init : CellStart g b n c)
    (wire : Wired g b endAt) (room : cutoff d c b < endAt) (i : Fin r) :
    Match (g.node i) guard (b+d.val) (cutoff d c b) := by
  have lo := (bounds d c b).1
  refine ⟨lo, ?_, fun t early late => init.before wire (by omega) early late i⟩
  rw [wire i _ lo room]
  cases h : all c
  · obtain ⟨s, bit⟩ := zero h
    refine ⟨s, ?_⟩
    have u := g.causal i s (cutoff d c b)
    have v := g.recent i s (cutoff d c b)
    simp only [cutoff, wait, h, Bool.false_eq_true, if_false] at u v ⊢
    obtain ⟨⟨_, _, _, _, _, pin⟩, _⟩ :=
      during (init s).2 (i := g.tap i s (b+max 1 d.val)) (by omega) (by omega)
    rw [pin, bit]
    decide
  · obtain ⟨s, fresh⟩ := g.prompt i (cutoff d c b)
    refine ⟨s, ?_⟩
    rw [fresh, show cutoff d c b = b+d.val+2 by simp [cutoff, wait, h, Nat.add_assoc],
      (polls (init s).2).2.2.2.2.2]
    cases c s <;> decide

theorem CellStart.after (init : CellStart g b n c)
    (wire : Wired g b endAt) (lt : t < endAt)
    (lo : cutoff d c b ≤ t) (hi : t < cutoff d c b + 4) (i : Fin r) :
    guard.matches ((g.node i).input t).rawInputs := by
  have mid (s : Fin r) := (body (init s).2 (init.first wire (by omega) s)).1
  obtain ⟨early, start, _⟩ := bounds d c b
  rw [wire i t (by omega) lt]
  by_cases high : b+d.val+2 ≤ t
  · obtain ⟨s, fresh⟩ := g.prompt i t
    refine ⟨s, ?_⟩
    rw [fresh, (mid s t (by omega) hi).2.2, decide_eq_true high]
    cases c s <;> decide
  have no : all c = false := by
    unfold cutoff wait at lo
    split at lo <;> first | omega | simp_all only [Bool.not_eq_true]
  obtain ⟨s, bit⟩ := zero no
  have u := g.causal i s t
  have v := g.recent i s t
  refine ⟨s, ?_⟩
  rw [(mid s (g.tap i s t) (by omega) (by omega)).2.2, bit,
    decide_eq_false (show ¬b+d.val+2 ≤ g.tap i s t by omega)]
  decide

def row (cs : List (Column r)) (i : Fin r) := cs.map fun c => c i

def Feed (g : Group r a d z) (b : Nat) (cs : List (Column r)) :=
  ∀ i j, j < cs.length →
    ((g.log i).record b).consumed ++ row (cs.take (j+1)) i <+:
      ((g.log i).record (b+clocks d.val (cs.take j))).accepted

def Ready (g : Group r a d z) (b : Nat) (cs : List (Column r)) :=
  ∀ i, At d ((g.node i).state b) cs.length

variable {cs : List (Column r)}

theorem beginCell (start : Ready g b (c::cs)) (fed : Feed g b (c::cs)) :
    CellStart g b cs.length c ∧
    ∀ i, ((g.log i).record (b+1)).consumed = ((g.log i).record b).consumed ++ [c i] := by
  have data (i : Fin r) : ∃ tail, ((g.log i).record b).accepted =
      ((g.log i).record b).consumed ++ c i :: tail := by
    obtain ⟨tail, eq⟩ := fed i 0 (by simp)
    exact ⟨tail, by simpa [clocks, count, row] using eq.symm⟩
  have s (i : Fin r) := reserve (g.log i) (n := cs.length) (start i) (data i)
  exact ⟨fun i => ⟨start i, (s i).1⟩, fun i => (s i).2⟩

theorem advance (init : CellStart g b cs.length c) (fed : Feed g b (c::cs))
    (wire : Wired g b endAt) (room : cutoff d c b < endAt) :
    Ready g (cutoff d c b+4) cs ∧ Feed g (cutoff d c b+4) cs ∧
    ∀ i, ((g.log i).record (cutoff d c b+4)).consumed =
      ((g.log i).record b).consumed ++ [c i] := by
  have s (i : Fin r) := body (init i).2 (init.first wire room i)
  have sent := (beginCell (g := g) (b := b) (cs := cs) (c := c) (fun i => (init i).1) fed).2
  have used (i : Fin r) := ((s i).1.keeps (g.log i) (i := cutoff d c b+4)
    (by have := (bounds d c b).2.1; omega) (Nat.le_refl _)).trans (sent i)
  refine ⟨fun i => (s i).2, ?_, used⟩
  intro i j bound
  rw [used]
  have next := fed i (j+1) (by simpa using bound)
  simpa [Duration.split, cutoff, row, Nat.add_assoc] using next

/-- The interval of low samples extends through the last three ticks
after the first hit. With d = 0 this specifies every clock on D. -/
def Wave (g : Group r a d z) (b : Nat) (cs : List (Column r)) :=
  ∀ i j (ok : j < cs.length),
    let h := b + clocks d.val (cs.take j)
    ∀ t, h+d.val ≤ t → t < cutoff d cs[j] h+4 →
      (guard.matches ((g.node i).input t).rawInputs ↔ cutoff d cs[j] h ≤ t)

structure Result (g : Group r a d z) (b : Nat) (cs : List (Column r)) : Prop where
  last : ∀ i, At d ((g.node i).state (b+clocks d.val cs)) 0
  sent : ∀ i, ((g.log i).record (b+clocks d.val cs)).consumed =
    ((g.log i).record b).consumed ++ row cs i
  active : ∀ i t, b ≤ t → t ≤ b+clocks d.val cs → ((g.node i).state t).phase.busy
  wave : Wave g b cs

theorem run (start : Ready g b cs) (fed : Feed g b cs)
    (wire : Wired g b endAt) (room : b+clocks d.val cs ≤ endAt) :
    Result g b cs := by
  induction cs generalizing b
  · have empty : clocks d.val ([] : List (Column r)) = 0 := by simp [clocks, count]
    refine ⟨by simpa [empty, Ready] using start, by simp [row, empty], ?_, by simp [Wave]⟩
    intro i t lo hi
    rw [show t = b by omega]
    exact (stop (start i)).1
  rename_i c cs ih
  have step : b+clocks d.val (c::cs) = cutoff d c b+4+clocks d.val cs := by
    rw [Duration.split, cutoff]; omega
  rw [step] at room
  have limit : cutoff d c b < endAt := by omega
  have init := (beginCell start fed).1
  obtain ⟨cut, credit, tx⟩ := advance init fed wire limit
  have pos := (bounds d c b).2.1
  have more := ih cut credit (fun i t lo hi => wire i t (by omega) hi) room
  refine ⟨by simpa only [step] using more.last, ?_, ?_, ?_⟩
  · intro i
    rw [step, more.sent, tx]
    simp [row]
  · intro i t lo hi
    rw [step] at hi
    by_cases later : cutoff d c b+4 ≤ t
    · exact more.active i t later hi
    by_cases eq : t = b
    · have ph : ((g.node i).state b).phase = .boundary := (init i).1.1
      simp [eq, ph, Phase.busy]
    exact ((body (init i).2 (init.first wire limit i)).1 t (by omega) (by omega)).1
  intro i j ok
  cases j
  · simp only [List.take_zero, show clocks d.val ([] : List (Column r)) = 0 by simp [clocks, count],
      Nat.add_zero, List.getElem_cons_zero]
    intro t lo hi
    exact ⟨fun hit => Classical.byContradiction fun h => Bool.noConfusion
      ((init.before wire (by omega) lo (Nat.lt_of_not_ge h) i).symm.trans hit),
      fun h => init.after wire (by omega) h hi i⟩
  rename_i j
  simpa [Duration.split, cutoff, Nat.add_assoc] using more.wave i j (by simpa using ok)

/-- The first host delivery allows reservation at b. Subsequent
credits may arrive while the stream is running. -/
structure Launch (g : Group r a d z) (f b : Nat) (cs : List (Column r)) : Prop where
  earlier : f < b
  some : 0 < cs.length
  fetch : ∀ i, Fetch ((g.node i).state f) 0
  length : ∀ i, ((g.node i).state f).remaining.toNat = cs.length
  blocked : ∀ i t, f < t → t < b → ((g.node i).state t).phase = .boundary →
    ((g.node i).state t).canReserve = false
  credits : Feed g b cs
  feedback : Wired g b (b+clocks d.val cs)

/-- F is the first post-edge clock with BUSY clear. -/
def Fell (q : Node a d z) (f F : Nat) :=
  (∀ t, f ≤ t → t ≤ F → (q.state t).phase.busy) ∧
  (q.state (F+1)).phase = .completed ∧ (q.state (F+1)).pins = z

variable {f k : Nat}

theorem Launch.complete (a₀ : Launch g f b cs) :
    Result g b cs ∧ ∀ i, Fell (g.node i) f (b+clocks d.val cs) := by
  obtain ⟨n, len⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a₀.some)
  have primed (i : Fin r) {t : Nat} (lo : f < t) (hi : t ≤ b) :=
    (prime (g.log i) (a₀.fetch i) ((a₀.length i).trans len) (a₀.blocked i) lo hi).1
  have start : Ready g b cs := fun i => by rw [len]; exact primed i a₀.earlier (Nat.le_refl b)
  have result := run start a₀.credits a₀.feedback (Nat.le_refl _)
  refine ⟨result, fun i => ⟨?_, (stop (result.last i)).2⟩⟩
  intro t lo hi
  by_cases late : b ≤ t
  · exact result.active i t late hi
  by_cases eq : t = f
  · simp [eq, (a₀.fetch i).1, Phase.busy]
  have ph : ((g.node i).state t).phase = .boundary := (primed i (by omega) (by omega)).1
  simp [ph, Phase.busy]

theorem cardinality {u : Group r a 0 z} {x : Rows r k}
    (h : Launch u 91 337 (columns x)) (i : Fin r) :
    Fell (u.node i) 91 (337+5*k+count (columns x)) ∧
    ((u.log i).record (337+5*k+count (columns x))).consumed =
      ((u.log i).record 337).consumed ++ List.ofFn (x i) ∧
    337+5*k+count (columns x) < close k := by
  obtain ⟨out, elapsed⟩ := h.complete
  have len : (columns x).length = k := List.length_ofFn
  have own : row (columns x) i = List.ofFn (x i) := by simp [row, columns, column, Function.comp_def]
  simpa [shortest, duration, len, Nat.add_assoc, own] using
    And.intro (elapsed i) (And.intro (out.sent i) (deadline x))

end Pinwheel.Collective.Duration
