import Pinwheel.Collective.CountBudget

/-! Use the idle drive as a barrier. All participants must already
have established the idle mask (a zero-length START and RELEASE
suffice in the public test). The first rise is the maximum of all
arrival times. From there the duration adds a sum of products. -/
namespace Pinwheel.Collective.Duration

open Program.StreamingReady Comparison Pipeline

variable {r a m t : Nat} {cs : List (Column r)} {g : Group r a 0 (sink 1)}
    {arrival : Fin r → Nat}

structure Barrier (g : Group r a 0 (sink 1)) (arrival : Fin r → Nat)
    (m : Nat) (cs : List (Column r)) : Prop where
  some : 0 < cs.length
  leader : ∃ i, arrival i = m
  upper : ∀ i, arrival i ≤ m
  idle : ∀ i t, t < arrival i+92 → ((g.node i).state t).pins = sink 1
  fetch : ∀ i, Fetch ((g.node i).state (arrival i+91)) 0
  length : ∀ i, ((g.node i).state (arrival i+91)).remaining.toNat = cs.length
  blocked : ∀ i t, arrival i+91 < t → t < m+337 →
    ((g.node i).state t).phase = .boundary → ((g.node i).state t).canReserve = false
  wire : Wired g 0 (m+337+clocks 0 cs)

namespace Barrier
variable (h : Barrier g arrival m cs)
include h

theorem ready (i : Fin r) (lo : arrival i+92 ≤ t) (hi : t ≤ m+337) :
    At 0 ((g.node i).state t) cs.length := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.some)
  rw [e]
  exact (prime (g.log i) (h.fetch i) ((h.length i).trans e) (h.blocked i) lo hi).1

theorem first (i : Fin r) (hi : t < m+337) :
    guard.matches ((g.node i).input t).rawInputs ↔ t < m+92 := by
  rw [h.wire i t (by simp) (by omega)]
  have now (s : Fin r) : g.tap i s t = t := by
    exact Nat.le_antisymm (g.causal i s t) (g.recent i s t)
  constructor
  · rintro ⟨s, drive⟩
    have := h.upper s
    apply Classical.byContradiction
    intro no
    rw [now, (h.ready s (t := t) (by omega) (by omega)).2.2.2.2] at drive
    exact drive rfl
  intro before
  obtain ⟨s, last⟩ := h.leader
  refine ⟨s, ?_⟩
  rw [now, h.idle s t (by omega)]
  decide

theorem complete (fed : Feed g (m+337) cs) :
    Result g (m+337) cs ∧ ∀ i, Fell (g.node i) (arrival i+91) (m+337+duration cs) := by
  have start : Ready g (m+337) cs := fun i => h.ready i (by have := h.upper i; omega) (Nat.le_refl _)
  have ok := run start fed (endAt := m+337+clocks 0 cs)
    (fun i t _ hi => h.wire i t (by simp) hi) (Nat.le_refl _)
  refine ⟨ok, fun i => ?_⟩
  rw [← shortest]
  refine ⟨?_, (stop (ok.last i)).2⟩
  intro t lo hi
  by_cases late : m+337 ≤ t
  · exact ok.active i t late hi
  by_cases eq : t = arrival i+91
  · simp [eq, (h.fetch i).1, Phase.busy]
  have ph := (h.ready i (t := t) (by omega) (by omega)).1
  simp [Nat.ne_of_gt h.some] at ph
  simp [ph, Phase.busy]

end Barrier

def unpack (t k : Nat) :=
  let value := t-337-5*k
  (value/(k+1), value%(k+1))

theorem paired (cs : List (Column r)) (n : Nat) :
    unpack ((cs.length+1)*n+337+duration cs) cs.length = (n, count cs) := by
  have hi : count cs < cs.length+1 := Nat.lt_succ_of_le List.countP_le_length
  have eq : (cs.length+1)*n+337+duration cs-337-5*cs.length = count cs + (cs.length+1)*n := by
    unfold duration; omega
  simp [unpack, eq, Nat.add_mul_div_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

/-! Another option keeps the default idle mask. Spend one known
all-one column to absorb two clocks of skew in the first deliveries. -/
structure Training (g : Group r a 0 {}) (arrival : Fin r → Nat)
    (b n : Nat) : Prop where
  first : ∃ i, arrival i = b
  starts : ∀ i, b ≤ arrival i ∧ arrival i ≤ b+2
  quiet : ∀ i t, b ≤ t → t < arrival i → ((g.node i).state t).pins = {}
  boundary : ∀ i, At 0 ((g.node i).state (arrival i)) (n+1)
  offered : ∀ i, ∃ tail, ((g.log i).record (arrival i)).accepted =
    ((g.log i).record (arrival i)).consumed ++ true :: tail
  wire : Wired g b (b+3)

namespace Training
variable {u : Group r a 0 {}} {b n : Nat}
variable (h : Training u arrival b n)
include h

theorem agrees (i : Fin r) : Match (u.node i) guard (arrival i+0) (b+2) := by
  have data (s : Fin r) := (reserve (u.log s) (h.boundary s) (h.offered s)).1
  have now (s : Fin r) (t : Nat) : u.tap i s t = t :=
    Nat.le_antisymm (u.causal i s t) (u.recent i s t)
  have lo := h.starts i
  refine ⟨lo.2, ?_, ?_⟩
  · obtain ⟨s, first⟩ := h.first
    rw [h.wire i (b+2) (by simp) (by omega)]
    have pin := (polls (data s)).2.2.2.2.2
    rw [first] at pin
    simp only [Fin.val_zero, Nat.add_zero] at pin
    exact ⟨s, by rw [now, pin]; decide⟩
  intro t lower hi
  rw [Bool.eq_false_iff, Ne, h.wire i t (by simp; omega) (by omega)]
  rintro ⟨s, drive⟩
  have early := h.starts s
  rw [now] at drive
  rcases Nat.lt_trichotomy t (arrival s) with lt | eq | gt
  · exact drive (by rw [h.quiet _ _ (by omega) lt])
  · exact drive (by rw [eq, (h.boundary s).2.2.2.2])
  exact drive (by rw [show t = arrival s+1 by omega, (data s).1.2.2.2.2.2]; rfl)

theorem synchronized (i : Fin r) :
    At 0 ((u.node i).state (b+6)) n ∧
    ((u.log i).record (b+6)).consumed = ((u.log i).record (arrival i)).consumed ++ [true] := by
  obtain ⟨data, tx⟩ := reserve (u.log i) (h.boundary i) (h.offered i)
  obtain ⟨trace, endAt⟩ := body data (h.agrees i)
  have hi := (h.starts i).2
  exact ⟨endAt, (trace.keeps (u.log i) (i := b+6) (by omega) (Nat.le_refl _)).trans tx⟩

end Training

end Pinwheel.Collective.Duration
