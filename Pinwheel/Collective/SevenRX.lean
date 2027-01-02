import Pinwheel.Collective.SevenClamp

/-! Why a final RX word from one input cannot replace the local
terminal predicate. Allow arbitrary decoding of the retained data,
and let the sampler choose a different contact for each bit. -/
namespace Pinwheel.Collective.Seven

namespace Strategy

variable (p : Strategy) {n : Nat}

def FromRX (n : Nat) (lane : Participant → Bool → Side)
    (width : Participant → Bool → Nat)
    (decode : ∀ i b, (Fin (width i b) → Bool) → Bool) : Prop :=
  ∀ j x i, i ≠ j → ∃ bits,
    p.output j x n i = decode i (x i) bits ∧
    ∀ k, ∃ pair ∈ p.trace j x n, bits k = !(pair (lane i (x i)))

theorem clamped (j x) {row} (mem : row ∈ p.trace j x n) : row (bank j) = true := by
  induction n
  · simp [trace] at mem
  rename_i k ih
  rw [trace, List.mem_cons] at mem
  rcases mem with h|h
  · rw [h]
    simp
  exact ih h

variable {p} {lane : Participant → Bool → Side} {width : Participant → Bool → Nat}
    {decode : ∀ i b, (Fin (width i b) → Bool) → Bool}

theorem FromRX.blind (recorder : p.FromRX n lane width decode)
    (j x i) (ok : i ≠ j) (stuck : lane i (x i) = bank j) :
    p.output j x n i = decode i (x i) (fun _ => false) := by
  obtain ⟨bits, out, sample⟩ := recorder j x i ok
  rw [out]
  apply congrArg
  funext k
  obtain ⟨row, mem, eq⟩ := sample k
  simp [eq, stuck, p.clamped j x mem]

theorem noRX (recorder : p.FromRX n lane width decode) : ¬p.Works n := by
  apply p.noSingleLane lane
  intro j x i ok stuck
  exact (recorder.blind j x i ok stuck).trans
    (recorder.blind j (allSay (x i)) i ok stuck).symm

end Strategy

end Pinwheel.Collective.Seven
