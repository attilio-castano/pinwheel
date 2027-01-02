import Pinwheel.Collective.Rule

/-! Construct a wire satisfying every local timing contract from the
logical solution. The only external hypothesis is the requester's
master waveform, with a low after each sample. -/
namespace Pinwheel.Collective.Rules

open Greedy

variable {g : Grid} {u wire master : Trace Bool} {i j a : Nat}
    {rs : List (Rule g)}

def Rule.offset (r : Rule g) (u : Trace Bool) := (!r.reads.all u).toNat

def Rule.drive (r : Rule g) (d t : Nat) :=
  (List.range g.size).any fun j =>
    let start := g.slot j+d - (if r.invert then r.width else 0)
    r.output j && decide (start ≤ t ∧ t < start+r.width)

def line (master u : Trace Bool) (rs : List (Rule g)) (t : Nat) :=
  master t || rs.any fun r => r.drive (r.offset u) t

theorem Rule.exact (r : Rule g) (d t : Nat) : r.drive d t ↔ r.sinks d t := by
  simp only [drive, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun ⟨j, _, bit, seen⟩ => ⟨j, bit, seen⟩
  exact fun ⟨j, bit, seen⟩ => ⟨j, r.outputs j bit, bit, seen⟩

theorem Rule.atSlot (r : Rule g) (u : Trace Bool) (j : Nat) :
    r.drive (r.offset u) (g.slot j) = r.value u j := by
  have small : r.offset u ≤ 1 := by unfold offset; cases r.reads.all u <;> decide
  have eq : r.covers (r.offset u) j (g.slot j) ↔ (r.reads.all u != r.invert) := by
    rw [single r small]
    unfold offset
    cases r.reads.all u <;> cases r.invert <;> decide
  rw [Bool.eq_iff_iff, Rule.exact, value, Bool.and_eq_true, ← eq]
  constructor
  · rintro ⟨i, bit, hold⟩
    obtain rfl := aligned r small hold
    exact ⟨bit,hold⟩
  exact fun ⟨bit,hold⟩ => ⟨j,bit,hold⟩

theorem consistent (eq : (network (g.samples master) rs).Fixed u) :
    g.samples (line master u rs) = u := by
  funext j
  have step := eq j
  simp only [network] at step
  exact Eq.trans (by simp only [Grid.samples, line, Rule.atSlot]) step.symm

theorem path {xs : List Nat} (ok : ∀ i ∈ xs, i < g.size)
    (recov : g.recovery wire) (start : a ≤ 1) : ∃ d, Listen g wire xs a d := by
  induction xs generalizing a
  · exact ⟨a, rfl⟩
  rename_i i xs ih
  have next : ∃ h, h ≤ 1 ∧ First wire (g.slot i+a) (g.slot i+h) := by
    by_cases on : wire (g.slot i+a)
    · exact ⟨a, start, Nat.le_refl _, on, fun _ ge _ => ge⟩
    refine ⟨1, by decide, by omega, recov _ (ok i (.head _)), ?_⟩
    intro t lo hit
    have ne : t ≠ g.slot i+a := fun h => on (h ▸ hit)
    omega
  obtain ⟨h, size, step⟩ := next
  obtain ⟨d, tail⟩ := ih (fun j hj => ok j (.tail i hj)) size
  exact ⟨d, h, step, tail⟩

theorem realize (reset : g.recovery master) (eq : (network (g.samples master) rs).Fixed u) :
    Nonempty (Execution g (g.samples master) rs (line master u rs)) := by
  have recov : g.recovery (line master u rs) := fun i hi => (Bool.or_eq_true _ _).mpr (.inl (reset i hi))
  refine ⟨⟨fun r => r.offset u, ?_, recov, ?_⟩⟩
  · intro r _
    obtain ⟨d, go⟩ := path r.inputs recov (a := 0) (by decide)
    have ⟨small, zero⟩ := listen r.inputs recov (by decide) go
    simp only [consistent eq, true_and] at zero
    have same : r.offset u = d := by
      unfold Rule.offset
      cases yes : r.reads.all u <;> simp [yes] at zero ⊢ <;> omega
    exact same.symm ▸ go
  intro i _
  simp only [line, Grid.samples, Bool.or_eq_true, List.any_eq_true, Rule.exact]

end Pinwheel.Collective.Rules
