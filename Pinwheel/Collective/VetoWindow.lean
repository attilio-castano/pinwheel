import Pinwheel.Collective.Causal
import Pinwheel.Collective.Compatibility

/-! Centered offers and replies. Time is measured in each
observer's local clocks. A tap reads the indicated clock of a
source. Even when these choices vary with time, the skew is
strictly smaller than the response latency. Only the decision
bit is promised. Local inputs and outputs of a party are aligned. -/
namespace Pinwheel.Collective.Compatibility.Window

variable {c k m t u : Nat}

def edge (c j : Nat) := 338+(2*c+2)*j

def center (c j : Nat) := edge c j+c

def Body (c j u : Nat) := edge c j ≤ u ∧ u ≤ edge c j+2*c

def Near (c t u : Nat) := u ≤ t+c ∧ t ≤ u+c

/-- The stamp may be different on each path and at every instant. -/
structure Taps (c m : Nat) where
  clock : Fin m → Fin m → Nat → Nat
  skew : ∀ i j t, Near c t (clock i j t)

structure Frame (c k : Nat) where
  idle : Nat
  read : Nat
  pulse : Nat → Nat → Prop
  endData : edge c k ≤ idle
  after : edge c k+c ≤ read
  latency : ∀ h u, pulse h u → h+c < u
  early : ∀ j : Fin k, ∀ u, Near c read u → pulse (center c j) u
  late : ∀ h u, idle ≤ h → u ≤ read+c → ¬pulse h u

theorem apart (c : Nat) {i j : Nat} (h : i < j) : edge c i+2*c+2 ≤ edge c j := by
  have step := Nat.mul_le_mul_left (2*c+2) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at step
  unfold edge
  omega

theorem same {i j : Nat} (a : Body c i t) (b : Body c j t) : i = j := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := apart c h; omega
  · exact h
  have := apart c h
  omega

theorem inside {i : Nat} (a : Near c (center c i) t) : Body c i t := by
  unfold Near center at a
  unfold Body
  omega

abbrev Events (m : Nat) := Trace (Fin m → Prop)

def Offering (x : Local k) (c u : Nat) :=
  ∃ j, x j = .supply ∧ Body c j u

def Testing (f : Frame c k) (x : Local k) (t : Nat) :=
  f.idle ≤ t ∨ ∃ j, x j = .need ∧ t = center c j

variable (f : Frame c k) (x : Profile m k) (w : Taps c m)

def Veto (e : Events m) (i s : Fin m) (t : Nat) :=
  ∃ h, e h s ∧ f.pulse h (w.clock i s t)

def High (e : Events m) (i : Fin m) (t : Nat) :=
  ∀ s, ¬Offering (x s) c (w.clock i s t) ∧ ¬Veto f w e i s t

def Hit (e : Events m) (t : Nat) (i : Fin m) :=
  Testing f (x i) t ∧ High f x w e i t

def fire (e : Events m) (t : Nat) (i : Fin m) :=
  Hit f x w e t i ∧ ∀ j, j < t → ¬e j i

theorem earlier {e a : Events m} (same : Earlier e a t) (i s : Fin m) :
    Veto f w e i s t → Veto f w a i s t := by
  rintro ⟨h, on, out⟩
  have := f.latency _ _ out
  have le := (w.skew i s t).1
  exact ⟨h, by rwa [← same h (by omega)], out⟩

theorem causal (e a : Events m) (t : Nat) (h : Earlier e a t) :
    fire f x w e t = fire f x w a t := by
  funext i
  apply propext
  have eq : ∀ s, Veto f w e i s t ↔ Veto f w a i s t := fun s =>
    ⟨earlier f w h i s, earlier f w (fun j hj => (h j hj).symm) i s⟩
  simp only [fire, Hit, High, eq]
  grind [Earlier]

def network : Causal (Fin m → Prop) := ⟨fire f x w, causal f x w⟩

def events : Events m := (network f x w).solve (fun _ _ => False)

theorem unique (e : Events m) (h : (network f x w).Fixed e) : e = events f x w :=
  (network f x w).unique h ((network f x w).fixed _)

variable {f x w} {e : Events m}
    (ok : (network f x w).Fixed e)
include ok

theorem atTime (i : Fin m) (t : Nat) : e t i ↔ fire f x w e t i :=
  Iff.of_eq (congrFun (ok t) i)

theorem missing {i : Fin m} (a : e t i) (b : t < f.idle) :
    (∃ j : Fin k, t = center c j) ∧ ¬Good x := by
  obtain ⟨test, hi⟩ := ((atTime ok i t).mp a).1
  obtain ⟨j, need, rfl⟩ := test.resolve_left (Nat.not_le.mpr b)
  refine ⟨⟨j, rfl⟩, fun good => ?_⟩
  obtain ⟨s, supply⟩ := good j ⟨i, need⟩
  exact (hi s).1 ⟨j, supply, inside (w.skew i s _)⟩

theorem someEarly : (∃ t i, t < f.idle ∧ e t i) ↔ ¬Good x := by
  constructor
  · rintro ⟨_, _, before, a⟩
    exact (missing ok a before).2
  intro bad
  apply Classical.byContradiction
  intro empty
  apply bad
  rintro j ⟨i, need⟩
  apply Classical.byContradiction
  intro no
  have lt := apart c j.isLt
  have bound : center c j < f.idle := by have := f.endData; unfold center; omega
  have prev : ∀ h, h < f.idle → ∀ s, ¬e h s := fun h hh s a => empty ⟨h, s, hh, a⟩
  apply prev _ bound i
  rw [atTime ok]
  refine ⟨⟨Or.inr ⟨j, need, rfl⟩, ?_⟩, fun h b => prev _ (Nat.lt_trans b bound) i⟩
  intro s
  have near := w.skew i s (center c j)
  constructor
  · rintro ⟨l, supply, within⟩
    have eq : l = j := Fin.ext (same within (inside near))
    exact no ⟨s, eq ▸ supply⟩
  rintro ⟨h, on, pulse⟩
  have := f.latency _ _ pulse
  exact prev _ (by unfold Near at near; omega) s on

/-- The reader can see different delays than the detector. -/
theorem decision (v : Taps c m) (i : Fin m) :
    High f x v e i f.read ↔ Good x := by
  constructor
  · intro hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨t, s, b, a⟩ := (someEarly ok).mpr bad
    obtain ⟨j, rfl⟩ := (missing ok a b).1
    exact (hi s).2 ⟨_, a, f.early _ _ (v.skew i s _)⟩
  intro good s
  have near := v.skew i s f.read
  constructor
  · rintro ⟨j, _, _, upper⟩
    have := apart c j.isLt
    have le := f.after
    unfold Near at near
    omega
  rintro ⟨h, on, pulse⟩
  rcases Nat.lt_or_ge h f.idle with lt | ge
  · exact (missing ok on lt).2 good
  exact f.late _ _ ge near.1 pulse

omit ok

/-- Immediate veto with a final-cell marker and one long pulse. -/
def immediate (pos : 1 ≤ c) (small : c ≤ 3) (width : k ≤ 62) : Frame c k := by
  refine ⟨edge c k+2*(2*c+2), edge c k+3*c-1,
    fun h u => h+4 ≤ u ∧ u ≤ h+4+64*(2*c+2), ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro h u p
    omega
  · intro j u near
    have lt := apart c j.isLt
    have le := Nat.mul_le_mul_left (2*c+2) width
    unfold center
    unfold Near at near
    unfold edge at *
    omega
  intro h u a b
  omega

/-- A local latch polls from E+2. The reader takes one sample. -/
def delayed (k : Nat) (pos : 1 ≤ c) (small : c ≤ 3) : Frame c k := by
  refine ⟨edge c k+4, edge c k+8+c, fun h u =>
    let poll := max (h+5) (edge c k+2)
    poll+6 ≤ u ∧ u ≤ poll+6+2*c, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro h u p
    dsimp at p
    omega
  · intro j u near
    have lt := apart c j.isLt
    unfold Near at near
    dsimp [center]
    rw [Nat.max_eq_right (by omega)]
    omega
  intro h u a b
  dsimp
  omega

variable {lo : 1 ≤ c} {hi : c ≤ 3}

def Request (x : Profile m k) (c : Nat) (t : Nat) (i : Fin m) :=
  ∃ j : Fin k, t = center c j ∧ x i j = .need ∧ ∀ s, x s j ≠ .supply

def Eligible (x : Profile m k) (c : Nat) (t : Nat) (i : Fin m) :=
  t = edge c k+4 ∨ Request x c t i

theorem observes (lo : 1 ≤ c) (hi : c ≤ 3) (e : Events m) (i : Fin m)
    (pre : t ≤ edge c k+4) :
    Hit (delayed k lo hi) x w e t i ↔ Eligible x c t i := by
  have silent (s : Fin m) : ¬Veto (delayed k lo hi) w e i s t := by
    rintro ⟨h, _, on⟩
    have := (w.skew i s t).1
    dsimp [delayed] at on
    omega
  constructor
  · rintro ⟨idle | ⟨j, need, rfl⟩, all⟩
    · exact Or.inl (Nat.le_antisymm pre idle)
    refine Or.inr ⟨j, rfl, need, fun s yes => ?_⟩
    exact (all s).1 ⟨j, yes, inside (w.skew i s _)⟩
  rintro (rfl | ⟨j, rfl, need, none⟩)
  · refine ⟨Or.inl (Nat.le_refl _), fun s => ⟨?_, silent s⟩⟩
    rintro ⟨j, _, _, le⟩
    have := apart c j.isLt
    have near := (w.skew i s (edge c k+4)).2
    omega
  refine ⟨Or.inr ⟨j, need, rfl⟩, fun s => ⟨?_, silent s⟩⟩
  rintro ⟨l, supply, on⟩
  have eq : l = j := Fin.ext (same on (inside (w.skew i s _)))
  exact none s (eq ▸ supply)

include ok in
theorem first (i : Fin m) : e t i ↔ Hit f x w e t i ∧ ∀ j, j < t → ¬Hit f x w e j i := by
  rw [atTime ok]
  unfold fire
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro prev j lt hit
    exact prev _ lt ((atTime ok i j).mpr ⟨hit, fun l hl => prev _ (Nat.lt_trans hl lt)⟩)
  exact fun prev j lt on => prev _ lt ((atTime ok i j).mp on).1

theorem limit {i : Fin m} (yes : Eligible x c t i) : t ≤ edge c k+4 := by
  rcases yes with rfl | ⟨j, rfl, _⟩
  · omega
  have := apart c j.isLt
  unfold center
  omega

theorem fires (h : (network (delayed k lo hi) x w).Fixed e) (i : Fin m) :
    e t i ↔ Eligible x c t i ∧ ∀ j, j < t → ¬Eligible x c j i := by
  rw [first h]
  constructor
  · rintro ⟨a, prev⟩
    have lt : t ≤ edge c k+4 := by
      apply Nat.le_of_not_lt
      intro late
      exact prev _ late ((observes lo hi e i (Nat.le_refl _)).mpr (Or.inl rfl))
    exact ⟨(observes lo hi e i lt).mp a, fun _ l yes =>
    prev _ l ((observes lo hi e i (limit yes)).mpr yes)⟩
  rintro ⟨a, prev⟩
  exact ⟨(observes lo hi e i (limit a)).mpr a, fun _ l yes =>
  prev _ l ((observes lo hi e i (by have := limit a; omega)).mp yes)⟩

theorem completes (h : (network (delayed k lo hi) x w).Fixed e) (i : Fin m) :
    ∃ t, t ≤ edge c k+4 ∧ e t i := by
  apply Classical.byContradiction
  intro no
  have last := (observes (x := x) (w := w) lo hi e i (Nat.le_refl _)).mpr (Or.inl rfl)
  refine no ⟨_, Nat.le_refl _, (atTime h i _).mpr ⟨last, ?_⟩⟩
  exact fun j lt a => no ⟨j, Nat.le_of_lt lt, a⟩

/-- Every clock within the skew window must see a sink. -/
theorem pulse_bound {start len : Nat} (margin : c ≤ t)
    (safe : ∀ u, Near c t u → start ≤ u ∧ u < start+len) :
    2*c+1 ≤ len ∧ (len = 2*c+1 → t = start+c) := by
  have first := safe (t-c) (by unfold Near; omega)
  have last := safe (t+c) (by unfold Near; omega)
  omega

/-- Each period reserves a boundary clock for release. -/
theorem period_bound {start p : Nat} (margin : c ≤ t)
    (safe : ∀ u, Near c t u → start ≤ u ∧ u+1 < start+p) :
    2*c+2 ≤ p ∧ (p = 2*c+2 → t = start+c) := by
  have first := safe (t-c) (by unfold Near; omega)
  have last := safe (t+c) (by unfold Near; omega)
  omega

end Pinwheel.Collective.Compatibility.Window
