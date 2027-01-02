import Pinwheel.Collective.Booking
import Pinwheel.Collective.GuardFlight

/-! Reverse the answers within each date. The accepted events are
in windows of width D+1 indexed by multiples of the low interval.
Even slots are boundary releases. Odd slots require approval.
This contract leaves the other raw samples unconstrained. -/
namespace Pinwheel.Collective.Booking

open Program.StreamingReady Cycle Pipeline

structure Layout (m D : Nat) (c : Profile) : Prop where
  many : 2 ≤ m
  stride : c.stride = width m * c.gap
  room : D < c.gap

def duration (c : Profile) := c.stride+c.gap

def slot (m j : Nat) := width m - j

def target (m j : Nat) (d : Day) := slot m j + (if enabled d j then 0 else 1)

def stamp (c : Profile) (a r : Nat) := a + r*c.gap

def Within (D a t : Nat) := a ≤ t ∧ t ≤ a+D

/-- Hitting a boundary is mandatory. The predicate may be
late by D ticks. If an approval is missing the whole second half
of the symbol, up to the boundary, must suppress a match. -/
structure Line (m D : Nat) (c : Profile) (x : Nat → Bool) (a : Nat) (d : Day) : Prop where
  yes : ∀ j, j < width m → enabled d j → x (stamp c a (slot m j)+D)
  no : ∀ j, j < width m → enabled d j = false →
    ∀ t, stamp c a (slot m j) ≤ t → t < stamp c a (slot m j + 1) → x t = false
  retry : ∀ j, j < width m → enabled d j = false → x (stamp c a (slot m j + 1)+D)
  boundary : x (a+duration c+D)

variable {b a D m j i x f t u n : Nat} {p : Program} {h : Execution b p}
variable {c : Profile} {d : Day}

theorem stamp_succ (c : Profile) (a j) : stamp c a (j+1) = stamp c a j + c.gap := by
  simp [stamp, Nat.succ_mul, Nat.add_assoc]

theorem stamp_le (c : Profile) (a) (le : i ≤ j) : stamp c a i ≤ stamp c a j := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem stamp_gap (c : Profile) (a) (lt : i < j) : stamp c a i + c.gap ≤ stamp c a j := by
  rw [← stamp_succ]
  exact stamp_le c a lt

theorem stamp_bounds (cfg : Layout m D c) (lt : j < width m) (a) :
    a+c.gap ≤ stamp c a (slot m j) ∧ stamp c a (slot m j) ≤ a+c.stride := by
  have first := stamp_le c a (i := 1) (j := slot m j) (by unfold slot; omega)
  have last := stamp_le c a (i := slot m j) (j := width m) (by unfold slot; omega)
  simpa [stamp, cfg.stride] using And.intro first last

theorem Layout.pos (cfg : Layout m D c) : 0 < width m := by
  have := cfg.many
  unfold width
  omega

theorem Line.hit (line : Line m D c (c.matchAt h) a d)
    (lt : j < width m) (start : Within D (stamp c a (slot m j)) f) :
    ∃ t, Within D (stamp c a (target m j d)) t ∧ Match h c.guard f t := by
  unfold Within at start
  unfold target
  cases y : enabled d j
  · have stop := line.retry j lt y
    rw [stamp_succ] at stop
    obtain ⟨t,hi,first⟩ := Profile.byTime (f := f) (by omega) stop
    refine ⟨t, ⟨?_, ?_⟩, first⟩
    · simp only [Bool.false_eq_true, if_false]
      apply Nat.le_of_not_gt
      intro early
      have fail := line.no j lt y t (Nat.le_trans start.1 first.1) early
      have trueAt : c.matchAt h t := first.2.1
      simp [trueAt] at fail
    simpa [stamp_succ] using hi
  obtain ⟨t,hi,first⟩ := Profile.byTime start.2 (line.yes j lt y)
  exact ⟨t, ⟨Nat.le_trans start.1 first.1, hi⟩, first⟩

theorem selected (lt : j < width m) (ok : i < m) (d : Day) :
    target m j d = slot m (2*i) ↔ j = 2*i ∧ d i := by
  unfold target slot enabled width
  unfold width at lt
  by_cases same : j = 2*i
  · subst j; cases hd : d i <;> simp [hd] <;> omega
  simp only [same, false_and, iff_false]
  split
  · omega
  rename_i miss
  have even : j%2 ≠ 1 := by intro one; simp [one] at miss
  omega

theorem read_slot {r l v : Nat} (align : v+l = stamp c a i + c.stride+1)
    (margin : D+l < c.gap) (mark : Within D (stamp c a r) t) :
    (c.wake t ≤ v ∧ v < t+c.stride+2) ↔ r = i := by
  unfold Profile.wake
  unfold Within at mark
  constructor
  · intro hit
    rcases Nat.lt_trichotomy r i with less | same | more
    · have := stamp_gap c a less; omega
    · exact same
    have := stamp_gap c a more
    omega
  intro eq
  subst r
  omega

theorem window (cfg : Layout m D c) (lt : j < width m) (ok : i < m)
    (expect : Within D (stamp c a (slot m j)) f)
    (first : Match h c.guard f t) {l v : Nat}
    (align : v+l = stamp c a (slot m (2*i)) + c.stride+1)
    (margin : D+l < c.gap) : f+2 ≤ v ∧ v < c.wake (t+c.stride) := by
  have atStart := stamp_bounds cfg lt a
  have checked := stamp_bounds cfg (j := 2*i) (by unfold width; omega) a
  have := first.1
  unfold Within at expect
  unfold Profile.wake
  omega

/-- The reader samples one G bit for each checkpoint. Each return
wire, and each such sample, can have a different delay l. -/
def Replies (m D : Nat) (c : Profile) (h : Execution b p) (a j : Nat) (d : Day) : Prop :=
  ∀ i, i < m → ∀ l v, v+l = stamp c a (slot m (2*i)) + c.stride+1 → D+l < c.gap →
    (h.state v).pins = if j = 2*i ∧ d i then {} else held

def Aligned (m D : Nat) (c : Profile) (h : Execution b p) (a x n : Nat) : Prop :=
  ∃ f, Within D (stamp c a (slot m (x % width m))) f ∧ c.Live h f 0 n

def localStep (d : Day) (j : Nat) := j + (enabled d j).toNat

theorem response (cfg : Layout m D c) (lt : j < width m) (pos : 0 < n)
    (row : p.fetch 1 = some .halt) (atTest : c.Live h f 0 (n+1))
    (expect : Within D (stamp c a (slot m j)) f)
    (mark : Within D (stamp c a (target m j d)) t)
    (first : Match h c.guard f t) : Replies m D c h a j d := by
  intro i ok l v align margin
  obtain ⟨lo,hi⟩ := window cfg lt ok expect first align margin
  simp only [atTest.pulse pos first row lo hi, read_slot align margin mark, selected lt ok]

theorem update (pos : 0 < width m) (x) (d : Day) :
    step m x d % width m = localStep d (x % width m) % width m ∧
    step m x d / width m = localStep d (x % width m) / width m + x / width m := by
  have eq : step m x d = localStep d (x % width m) + width m * (x / width m) := by
    have := Nat.mod_add_div x (width m)
    unfold step localStep
    omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos]
  exact ⟨rfl,rfl⟩

theorem slot_step (le : localStep d j < width m) :
    target m j d = slot m (localStep d j) + 1 := by
  unfold localStep at le ⊢
  unfold target slot
  cases h : enabled d j <;> simp [h] at le ⊢ <;> omega

theorem slot_last (lt : j < width m) (le : width m ≤ localStep d j) :
    localStep d j = width m ∧ target m j d = 1 := by
  unfold localStep at le ⊢
  unfold target slot
  cases h : enabled d j <;> simp [h] at le ⊢ <;> omega

theorem advanceWindow (le : localStep d j < width m)
    (hit : Within D (stamp c a (target m j d)) t) :
    Within D (stamp c (a+duration c) (slot m (localStep d j))) (t+c.stride) := by
  rw [slot_step le, stamp_succ] at hit
  unfold Within at *
  unfold stamp at *
  unfold duration
  omega

theorem nextJob (cfg : Layout m D c) (line : Line m D c (c.matchAt h) a d)
    (first : Within D (stamp c a 1) t) (live : c.Live h (t+c.stride) 0 (n+1)) (pos : 0 < n) :
    ∃ u, Within D (stamp c (a+duration c) (slot m 0)) u ∧ c.Live h u 0 n := by
  simp [Within, stamp] at first
  have le : t+c.stride ≤ a+duration c+D := by unfold duration; omega
  obtain ⟨v,hi,more⟩ := Profile.byTime le line.boundary
  refine ⟨v+c.stride, ?_, live.next pos more⟩
  have after := more.1
  simp only [Within, slot, Nat.sub_zero, stamp, ← cfg.stride]
  unfold duration at *
  omega

/-- One first match always occurs. Only a job completion gets
a second one. The extra match cannot alter any selected bit. -/
theorem day (cfg : Layout m D c) (line : Line m D c (c.matchAt h) a d)
    (row : p.fetch 1 = some .halt) {k : Nat} (start : Aligned m D c h a x k)
    (pos : 0 < n) (bill : k + x/width m = n + 1 + step m x d / width m) :
    Replies m D c h a (x % width m) d ∧ Aligned m D c h (a+duration c) (step m x d) n := by
  obtain ⟨f,wait,live⟩ := start
  have lt := Nat.mod_lt x cfg.pos
  obtain ⟨t,hit,first⟩ := line.hit lt wait
  obtain ⟨phase,turns⟩ := update cfg.pos x d
  rw [turns] at bill
  by_cases small : localStep d (x % width m) < width m
  · rw [Nat.div_eq_of_lt small] at bill
    rw [Nat.mod_eq_of_lt small] at phase
    rw [show k = n+1 by omega] at live
    refine ⟨response cfg lt pos row live wait hit first, t+c.stride, ?_, live.next pos first⟩
    rw [phase]
    exact advanceWindow small hit
  obtain ⟨eq,last⟩ := slot_last lt (Nat.le_of_not_gt small)
  rw [eq, Nat.div_self cfg.pos] at bill
  rw [eq, Nat.mod_self] at phase
  rw [show k = n+1+1 by omega] at live
  refine ⟨response cfg lt (by omega) row live wait hit first, ?_⟩
  rw [last] at hit
  unfold Aligned
  rw [phase]
  exact nextJob cfg line hit (live.next (by omega) first) pos

end Pinwheel.Collective.Booking
