import Pinwheel.Collective.RankClock

/-! A bank of counters after the final input bit. X is released
by the requester, and every private key input is high. From now on
X is the feedback of *all* participant outputs, including one's own.
Prove the deadlines and the joint replies without assuming a winner,
a prior schedule or progress after arming. -/
namespace Pinwheel.Collective.Rank

open Program.StreamingReady Pipeline

def Quiet (h : Execution a p) (t u : Nat) :=
  ∀ s, t ≤ s → s < u → quiet (h.state s).pins

variable {a b d t u n : Nat} {p : Program} {h : Execution a p} {v : Fin b → Bool}

def pause (b : Nat) := 1+4*b

theorem endTime (t b : Nat) : release t b = t+4+pause b := by
  unfold release pause
  omega

theorem pauses (ready : Armed h t n) (narrow : 2 ≤ u)
    (no : ∀ i < u, test h (t+i) = false) :
    Armed h (t+u) n ∧ Quiet h t (t+u) := by
  have eq : ∀ i, t+2 ≤ i → i ≤ t+u+2 → (h.state i).pins = {} := by
    intro i lo hi
    have atI := delayed (k := i-(t+2)) ready.ready (fun j hj => no j (by omega))
    rw [show t+(i-(t+2))+2 = i by omega] at atI
    exact atI.2.2.2.2.2
  refine ⟨⟨eq _ (by omega) (by omega), .inl (eq _ (by omega) (by omega)),
    delayed ready.ready no⟩, ?_⟩
  intro i lo hi
  have cases : i = t ∨ i = t+1 ∨ t+2 ≤ i := by omega
  rcases cases with rfl | rfl | later
  · exact .inl ready.openX
  · exact ready.pending
  exact .inl (eq _ later (by omega))

theorem front (w : Armed h t n) (yes : test h t) : Quiet h t (t+4) := by
  intro i lo hi
  have cases : i = t ∨ i = t+1 ∨ i = t+2 ∨ i = t+3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact .inl w.openX
  · exact w.pending
  · exact .inl w.ready.2.2.2.2.2
  exact .inl (hit w.ready yes).2.2.2.2.2

structure Panel (ι : Type) (a b : Nat) where
  width : 0 < b
  cost : ι → Nat
  value : ι → Fin b → Bool
  program : ι → Program
  image : ∀ i, Image (program i) (value i)
  engine : ∀ i, Execution a (program i)
  occupied : Nat → Bool
  valid : ∀ d, occupied d = true ↔ ∃ i, cost i = d

namespace Panel

variable {ι : Type} {bank : Panel ι a b} {base : Nat}

/-- Hardware connection and runtime policy in the ranking tail. -/
structure Wired (bank : Panel ι a b) (base : Nat) : Prop where
  join : ∀ t ≥ base, ∀ i, test (bank.engine i) t = true ↔
    ∀ j, ((bank.engine j).state t).pins.enabled.getLsbD 0 = false
  noRestart : ∀ i t, base ≤ t → ((bank.engine i).input t).command ≠ 3

def Round (bank : Panel ι a b) (d t : Nat) :=
  ∀ i, if bank.cost i < d then Rest ((bank.engine i).state t)
    else Armed (bank.engine i) t (bank.cost i - d)

theorem Round.go (r : bank.Round d t) (wire : bank.Wired base)
    (bound : base ≤ t) (i : ι) : test (bank.engine i) t := by
  apply (wire.join _ bound _).mpr
  intro j
  have reg := r j
  have pin : ((bank.engine j).state t).pins = {} := by
    split at reg
    · exact reg.2
    exact reg.openX
  rw [pin]
  decide

theorem Round.winner (r : bank.Round d t) (wire : bank.Wired base)
    (bound : base ≤ t) {i : ι} (eq : bank.cost i = d) :
    Frame (bank.engine i) t (bank.value i) := by
  have w := r i
  simp [eq] at w
  exact announce_all (bank.image i) w (r.go wire bound i)

theorem Round.block (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t)
    (somebody : bank.occupied d) (i : ι) (j : Nat) (less : j < pause b) :
    test (bank.engine i) (t+4+j) = false := by
  obtain ⟨k, eq⟩ := (bank.valid d).mp somebody
  have down := (r.winner wire bound eq).holds (u := t+4+j) (by omega)
    (by rw [endTime]; omega)
  apply Bool.eq_false_iff.mpr
  intro openWire
  have up := (wire.join _ (by omega) _).mp openWire k
  rw [up] at down
  contradiction

def later (bank : Panel ι a b) (d t : Nat) :=
  if bank.occupied d then release t b else t+4

theorem next_ge (bank : Panel ι a b) (d t : Nat) : t+4 ≤ bank.later d t := by
  grind [later, release]

theorem Round.survivor (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t)
    {i : ι} (more : d < bank.cost i) :
    Armed (bank.engine i) (bank.later d t) (bank.cost i - (d+1)) ∧
      Quiet (bank.engine i) (t+4) (bank.later d t) := by
  have ready := r i
  rw [if_neg (by omega), show bank.cost i-d = bank.cost i-(d+1)+1 by omega] at ready
  have stillIn := (rearm ready (r.go wire bound i)).1
  unfold later
  split
  · rename_i someKey
    rw [endTime]
    exact pauses stillIn (by unfold pause; have := bank.width; omega) (r.block wire bound someKey i)
  exact ⟨stillIn, by intro u a b; omega⟩

theorem Round.finished (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t)
    {i : ι} (done : bank.cost i < d) (later : t ≤ u) :
    Rest ((bank.engine i).state u) := by
  have frozen := r i
  rw [if_pos done] at frozen
  have prev := parked frozen (bank.image i).idle
    (fun s hs => wire.noRestart i s (Nat.le_trans bound hs)) (u-t)
  rwa [Nat.add_sub_of_le later] at prev

theorem Round.next (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t) :
    bank.Round (d+1) (bank.later d t) := by
  intro i
  split
  · by_cases done : bank.cost i < d
    · exact r.finished wire bound done (Nat.le_trans (Nat.le_add_right _ _) (bank.next_ge d t))
    have eq : bank.cost i = d := by omega
    rw [later, if_pos ((bank.valid _).mpr ⟨i, eq⟩)]
    exact (r.winner wire bound eq).endState
  exact (r.survivor wire bound (by omega : d < bank.cost i)).1

theorem Round.quiet_start (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t)
    (i : ι) : Quiet (bank.engine i) t (t+4) := by
  by_cases done : bank.cost i < d
  · exact fun _ hu _ => .inl (r.finished wire bound done hu).2
  have w := r i
  rw [if_neg done] at w
  exact front w (r.go wire bound i)

theorem Round.other (r : bank.Round d t) (wire : bank.Wired base) (bound : base ≤ t)
    {i : ι} (different : bank.cost i ≠ d) :
    Quiet (bank.engine i) (t+4) (bank.later d t) := by
  by_cases done : bank.cost i < d
  · exact fun _ hu _ => .inl (r.finished wire bound done (by omega)).2
  exact (r.survivor wire bound (by omega : d < bank.cost i)).2

def earlier (bank : Panel ι a b) : Nat → Nat
  | 0 => 0
  | d+1 => bank.earlier d + (bank.occupied d).toNat

def epoch (bank : Panel ι a b) (base d : Nat) := base + 4*d + pause b * bank.earlier d

@[simp] theorem first (bank : Panel ι a b) (base : Nat) : bank.epoch base 0 = base := by
  simp [epoch, earlier]

theorem bound (bank : Panel ι a b) (base d : Nat) : base ≤ bank.epoch base d := by
  grind [epoch]

theorem following (bank : Panel ι a b) (base d : Nat) :
    bank.epoch base (d+1) = bank.later d (bank.epoch base d) := by
  cases flag : bank.occupied d <;>
    simp [epoch, earlier, later, endTime, flag, Nat.mul_add]
  all_goals omega

theorem schedule (wire : bank.Wired base) (start : bank.Round 0 base) (d : Nat) :
    bank.Round d (bank.epoch base d) := by
  induction d
  · simpa
  rename_i d ih
  rw [following]
  exact ih.next wire (bank.bound _ _)

def Sunk (bank : Panel ι a b) (u lane : Nat) :=
  ∃ i, ((bank.engine i).state u).pins.enabled.getLsbD lane = true

theorem quiet_data {x : Pins} (e : quiet x) : x.enabled.getLsbD 1 ≠ true := by
  rcases e with rfl | rfl <;> decide

theorem quiet_strobe {x : Pins} (e : quiet x) : x.enabled.getLsbD 2 ≠ true := by
  rcases e with rfl | rfl <;> decide

theorem Round.strobe (r : bank.Round d t) (wire : bank.Wired base)
    (bound : base ≤ t) (lo : t ≤ u) (hi : u < bank.later d t) :
    bank.Sunk u 2 ↔ bank.occupied d ∧ ∃ j : Fin b, u = pulseAt t j.val := by
  constructor
  · rintro ⟨i, sink⟩
    have firstFour := r.quiet_start wire bound i
    have after : t+4 ≤ u := Nat.le_of_not_gt (fun e => quiet_strobe (firstFour u lo e) sink)
    have eq : bank.cost i = d := Classical.byContradiction fun ne =>
      quiet_strobe (r.other wire bound ne u after hi) sink
    have occ := (bank.valid _).mpr ⟨i, eq⟩
    rw [later, if_pos occ] at hi
    exact ⟨occ, ((r.winner wire bound eq).strobe after hi).mp sink⟩
  rintro ⟨occ, j, rfl⟩
  obtain ⟨k, eq⟩ := (bank.valid _).mp occ
  rw [later, if_pos occ] at hi
  refine ⟨k, ((r.winner wire bound eq).strobe ?_ hi).mpr ⟨j, rfl⟩⟩
  unfold pulseAt; omega

theorem Round.data (r : bank.Round d t) (wire : bank.Wired base)
    (bound : base ≤ t) (group : bank.occupied d) (j : Fin b)
    (lo : pulseAt t j.val ≤ u+2) (hi : u ≤ pulseAt t j.val+1) :
    bank.Sunk u 1 ↔ ∃ i, bank.cost i = d ∧ bank.value i j = true := by
  constructor
  · rintro ⟨i, sink⟩
    have first : t+4 ≤ u := by unfold pulseAt at lo; omega
    have last : u < bank.later d t := by
      rw [later, if_pos group, release]; unfold pulseAt at hi; omega
    have eq : bank.cost i = d := Classical.byContradiction fun ne =>
      quiet_data (r.other wire bound ne u first last) sink
    exact ⟨i, eq, ((r.winner wire bound eq).payload j lo hi).symm.trans sink⟩
  rintro ⟨i, eq, bit⟩
  exact ⟨i, ((r.winner wire bound eq).payload j lo hi).trans bit⟩

/-- Every interval between successive cost levels is empty or
contains exactly the strobes of one whole frame. Every bit is the
union over that level, with a two-clock early and one-clock late
read window. The same theorem works for any number of participants. -/
theorem ranked (wire : bank.Wired base) (start : bank.Round 0 base) (d : Nat) :
    (∀ t, bank.epoch base d ≤ t → t < bank.epoch base (d+1) →
      (bank.Sunk t 2 ↔ bank.occupied d ∧ ∃ j : Fin b,
        t = pulseAt (bank.epoch base d) j.val)) ∧
    (bank.occupied d → ∀ j : Fin b, ∀ t, pulseAt (bank.epoch base d) j.val ≤ t+2 →
      t ≤ pulseAt (bank.epoch base d) j.val+1 →
      (bank.Sunk t 1 ↔ ∃ i, bank.cost i = d ∧ bank.value i j)) := by
  have r := schedule wire start d
  constructor
  · intro t lo hi
    rw [following] at hi
    exact r.strobe wire (bank.bound _ _) lo hi
  exact fun o j _ lo hi => r.data wire (bank.bound _ _) o j lo hi

end Panel

end Pinwheel.Collective.Rank
