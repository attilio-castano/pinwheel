import Pinwheel.Collective.Causal
import Pinwheel.Collective.Greedy

/-! A one-wire rule tests earlier slots and emits a pulse or a
live row. Low represents true. A single low recovery tick per slot
turns the first missed test into a persistent one-tick offset. -/
namespace Pinwheel.Collective.Rules

open Greedy

structure Grid where
  first : Nat
  period : Nat
  size : Nat
  room : period ≤ first
  gap : 2 ≤ period

def Grid.slot (g : Grid) (i : Nat) := g.first+g.period*i

structure Rule (g : Grid) where
  reads : List Nat
  invert : Bool
  output : Trace Bool
  width : Nat
  narrow : 0 < width ∧ width < g.period
  inputs : ∀ i ∈ reads, i < g.size
  outputs : ∀ j, output j → j < g.size
  order : ∀ j, output j → ∀ i ∈ reads, i < j

variable {g : Grid} {u v wire : Trace Bool} {i j d : Nat}

def Rule.value (r : Rule g) (u : Trace Bool) (j : Nat) :=
  r.output j && (r.reads.all u != r.invert)

def Grid.samples (g : Grid) (wire : Trace Bool) (i : Nat) := wire (g.slot i)

def Grid.recovery (g : Grid) (wire : Trace Bool) :=
  ∀ i, i < g.size → wire (g.slot i+1)

def Listen (g : Grid) (wire : Trace Bool) : List Nat → Nat → Nat → Prop
  | [], a, b => a = b
  | i :: is, a, b => ∃ h, First wire (g.slot i+a) (g.slot i+h) ∧ Listen g wire is h b

theorem listen {a : Nat} {xs : List Nat} (ok : ∀ j ∈ xs, j < g.size)
    (recov : g.recovery wire) (start : a ≤ 1) (path : Listen g wire xs a d) :
    d ≤ 1 ∧ (d = 0 ↔ a = 0 ∧ xs.all (g.samples wire)) := by
  induction xs generalizing a
  · simp [Listen] at path
    simp [← path, start]
  rename_i i xs ih
  obtain ⟨h, first, more⟩ := path
  have lo := first.eligible
  have hi := first.earliest (g.slot i+1) (by omega) (recov _ (ok i (.head _)))
  have step : h = 0 ↔ a = 0 ∧ g.samples wire i := by
    constructor
    · intro e
      exact ⟨by omega, by simpa [e, Grid.samples] using first.active⟩
    rintro ⟨rfl,hit⟩
    have := first.earliest _ (by simp : g.slot i+0 ≤ g.slot i) hit
    omega
  have rest := ih (fun j hj => ok j (.tail i hj)) (by omega) more
  simp [rest.1, rest.2, step, and_assoc]

theorem prior (r : Rule g) (prev : Earlier u v j) : r.value u j = r.value v j := by
  unfold Rule.value
  by_cases on : r.output j
  · have eq : r.reads.all u = r.reads.all v := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [prev i (r.order j on i hi)]
    rw [eq]
  simp [on]

def Rule.covers (r : Rule g) (d j t : Nat) :=
  let start := g.slot j + d - (if r.invert then r.width else 0)
  start ≤ t ∧ t < start + r.width

def Rule.sinks (r : Rule g) (d t : Nat) :=
  ∃ j, r.output j ∧ r.covers d j t

theorem Grid.separate (earlier : i < j) :
    g.slot i + g.period ≤ g.slot j := by
  have := Nat.mul_le_mul_left g.period earlier
  simp only [Nat.mul_succ] at this
  unfold Grid.slot
  omega

theorem aligned (r : Rule g) (small : d ≤ 1) (inBody : r.covers d j (g.slot i)) : i = j := by
  have lo := r.narrow
  simp only [Rule.covers] at inBody
  rcases Nat.lt_trichotomy i j with a | a | a
  · have lim := Grid.separate (g := g) a
    split at inBody <;> omega
  · exact a
  have lim := Grid.separate (g := g) a
  split at inBody <;> omega

theorem single (r : Rule g) (small : d ≤ 1) :
    r.covers d j (g.slot j) ↔ (d = 0 ↔ r.invert = false) := by
  have lo := r.narrow
  have room : g.period ≤ g.slot j := Nat.le_trans g.room (Nat.le_add_right _ _)
  unfold Rule.covers
  cases r.invert <;> simp <;> omega

theorem sample (r : Rule g) (recov : g.recovery wire)
    (path : Listen g wire r.reads 0 d) :
    r.sinks d (g.slot j) ↔ r.value (g.samples wire) j := by
  obtain ⟨bound,chosen⟩ := listen r.inputs recov (by decide) path
  simp only [Rule.value, Bool.and_eq_true]
  have on : r.covers d j (g.slot j) ↔ (r.reads.all (g.samples wire) != r.invert) := by
    rw [single r bound, chosen]
    cases r.reads.all (g.samples wire) <;> cases r.invert <;> decide
  constructor
  · rintro ⟨i, bit, pin⟩
    obtain rfl := aligned r bound pin
    exact ⟨bit, on.mp pin⟩
  rintro ⟨bit, pass⟩
  exact ⟨j,bit,on.mpr pass⟩

theorem span (r : Rule g) {t : Nat} (small : d ≤ 1) (active : r.sinks d t) :
    t < g.slot g.size ∧ ∀ i ∈ r.reads, g.slot i < t := by
  obtain ⟨k, bit, cover⟩ := active
  have hi := Grid.separate (g := g) (r.outputs k bit)
  have pos := r.narrow
  unfold Rule.covers at cover
  refine ⟨?_, ?_⟩
  · split at cover <;> omega
  intro i ok
  have lo := Grid.separate (g := g) (r.order k bit i ok)
  split at cover <;> omega

theorem contribution (rs : List (Rule g)) (prev : Earlier u v j) :
    rs.any (fun r => r.value u j) = rs.any (fun r => r.value v j) := by
  induction rs
  · rfl
  rename_i r rs ih
  simp only [List.any_cons, ih, prior r prev]

def network (request : Trace Bool) (rs : List (Rule g)) : Causal Bool where
  update u j := request j || rs.any fun r => r.value u j
  prior u v j prev := by rw [contribution rs prev]

/-- The timing contract at a rule boundary. Offsets at consecutive
tests are inherited. The drive is a translated series of bodies.
The master is responsible for low at slot+1. -/
structure Execution (g : Grid) (request : Trace Bool) (rs : List (Rule g))
    (wire : Trace Bool) where
  lag : Rule g → Nat
  path : ∀ r ∈ rs, Listen g wire r.reads 0 (lag r)
  reset : g.recovery wire
  level : ∀ i, i < g.size →
    (wire (g.slot i) ↔ request i ∨ ∃ r ∈ rs, r.sinks (lag r) (g.slot i))

variable {rs : List (Rule g)} {request : Trace Bool}

theorem Execution.step (e : Execution g request rs wire) (ok : j < g.size) :
    g.samples wire j = (network request rs).update (g.samples wire) j := by
  rw [Bool.eq_iff_iff]
  simp only [network, Bool.or_eq_true, List.any_eq_true]
  rw [show g.samples wire j = wire (g.slot j) from rfl, e.level j ok]
  exact or_congr_right (exists_congr fun r => and_congr_right fun hr => sample (j := j) r e.reset (e.path r hr))

theorem Execution.correct (e : Execution g request rs wire) (seed : Trace Bool) :
    Earlier (g.samples wire) ((network request rs).solve seed) g.size := by
  intro j
  induction j using Nat.strongRecOn
  rename_i j ih
  intro ok
  rw [e.step ok, (network request rs).fixed seed j]
  exact (network request rs).prior _ _ _ fun i hi => ih i hi (by omega)

theorem Execution.finish (e : Execution g request rs wire)
    {r : Rule g} (member : r ∈ rs) {t : Nat} (active : r.sinks (e.lag r) t) :
    t < g.slot g.size := by
  have small := (listen r.inputs e.reset (by decide) (e.path r member)).1
  exact (span r small active).1

theorem extend (seed : Trace Bool) (more : List (Rule g)) (n : Nat)
    (later : ∀ r ∈ more, ∀ j, j < n → r.output j = false) :
    Earlier ((network request rs).solve seed) ((network request (rs++more)).solve seed) n := by
  intro j
  induction j using Nat.strongRecOn
  rename_i j ih
  intro ok
  have silent : ∀ u : Trace Bool, more.any (fun r => r.value u j) = false := by
    intro u
    rw [Bool.eq_false_iff, Ne, List.any_eq_true]
    rintro ⟨r, hr, on⟩
    simp [Rule.value, later r hr j ok] at on
  rw [(network request rs).fixed seed j, (network request (rs++more)).fixed seed j]
  have early := (network request rs).prior _ _ j (fun i hi => ih i hi (by omega))
  rw [early]
  simp only [network, List.any_append, silent, Bool.or_false]

end Pinwheel.Collective.Rules
