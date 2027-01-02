import Pinwheel.Collective.Window

/-! A deadline lower bound. Each three-clock frame shows the pair or
blanks it independently in the two phases. Its boundary has equal X,Y.
The closing waveform is arbitrary but fixed for the input length. -/
namespace Pinwheel.Collective.Order
open Comparison

namespace Deadline

structure Format where
  low : Bool
  high : Bool
  boundary : Bool
  deriving DecidableEq

def frame (f : Format) (p : Pair) : Wave :=
  [if f.low then p else (false,false), if f.high then p else (false,false),
   (f.boundary, f.boundary)]

/-- Two columns. With `less`, they encode 0b to 1b. Otherwise both
operands are the same. The first five common launch ticks are omitted. -/
def test (f : Format) (less b : Bool) : Wave :=
  frame f (false,less) ++ frame f (b,b)

def reply (delay r h : Nat) (w : Wave) (c d : Nat) : Pair :=
  ((line delay w c (d+r+2)).1, (line delay w c (d+2*r+h+3)).1)

def Reads (delay r h : Nat) (w : Wave) (out : Pair) (d : Nat) : Prop :=
  ∃ c, Matches delay w c d ∧ reply delay r h w c d = out

variable {f : Format} {w : Wave} {delay r h c d : Nat} {a b : Bool} {u v : Pair}

private theorem inFrame {i : Nat} (bound : i < 6) :
    raw (test f a b ++ w) i = raw (test f a b) i := by
  rw [raw, raw, List.getElem?_append_left]
  simpa [test, frame]

private theorem noFlag (seen : First (raw (test f a b ++ w)) (true,false) c) : 6 ≤ c := by
  have rule : ∀ f a b, ∀ i : Fin 6, raw (test f a b) i.val ≠ (true,false) := by
    intro fs
    cases fs
    decide +revert +kernel
  apply Nat.le_of_not_lt
  intro early
  exact rule f a b ⟨c, early⟩ ((inFrame early).symm.trans seen.1)

private theorem noRead (run : Matches delay (test f false b ++ w) c d) : 6 ≤ d := by
  have rule : ∀ f b, ∀ i : Fin 6, raw (test f false b) i.val ≠ (false,true) := by
    intro fs
    cases fs
    decide +revert +kernel
  apply Nat.le_of_not_lt
  intro early
  have hit := run.2.1
  have later := noFlag run.1
  simp [line, inFrame early, show d < c + delay by omega] at hit
  exact rule f b ⟨d, early⟩ (Prod.ext hit.1 hit.2)

private theorem sameOutput {e : Nat} (left : Reads delay r h w u d)
    (right : Reads delay r h w v e) : u = v := by
  obtain ⟨i, ⟨x, y⟩, rfl⟩ := left
  obtain ⟨j, ⟨z, q⟩, rfl⟩ := right
  have eq := Nat.le_antisymm (x.2 _ z.1) (z.2 _ x.1)
  subst j
  rw [Nat.le_antisymm (y.2 _ q.1) (q.2 _ y.1)]

private theorem visible (active : f.low ∨ f.high)
    (run : Matches delay (test f true b ++ w) c d) :
    d = if f.low then 0 else 1 := by
  obtain ⟨x, y⟩ := run
  cases low : f.low
  · have high : f.high = true := active.resolve_left (by simp [low])
    have hit := y.2 1 (by simp [line, raw, test, frame, low, high])
    have nz : d ≠ 0 := by
      intro zero
      have event := y.1
      simp [line, raw, test, frame, low, zero] at event
    simp
    omega
  · exact Nat.eq_zero_of_le_zero (y.2 0 (by simp [line, raw, test, frame, low]))

/-- With the minimum reader low phase the first capture lands exactly
one frame later and necessarily reveals the next bit. -/
private theorem nextBit (active : f.low ∨ f.high)
    (ok : Reads delay 1 h (test f true b ++ w) u d) : u.1 = b := by
  obtain ⟨c, matchAt, rfl⟩ := ok
  have clamp := noFlag matchAt.1
  rw [visible active matchAt]
  cases low : f.low
  · have high : f.high = true := active.resolve_left (by simp [low])
    simp [reply, line, raw, test, frame, low, high, show 4 < c + delay by omega]
  · simp [reply, line, raw, test, frame, low, show 3 < c + delay by omega]

/-- Three required tests already force a twelve-clock worst-case tail.
Two comparisons of smaller inputs must return the same two bits, and
the tie must return something else. Time zero is the first bit pair. -/
theorem bound {i j : Nat} (low : 0 < r) (high : 0 < h) (distinct : u ≠ v)
    (zero : Reads delay r h (test f true false ++ w) u i)
    (one : Reads delay r h (test f true true ++ w) u j)
    (tied : Reads delay r h (test f false false ++ w) v d) :
    2 ≤ r ∧ 6 + 12 ≤ d + 2*r + 2*h + 6 := by
  have active : f.low ∨ f.high := by
    by_cases on : f.low = true
    · exact Or.inl on
    by_cases also : f.high = true
    · exact Or.inr also
    have same : test f true false = test f false false := by simp [test, frame, on, also]
    rw [same] at zero
    exact False.elim (distinct (sameOutput zero tied))
  have minLow : 2 ≤ r := by
    by_cases first : r = 1
    · subst r
      exact False.elim (Bool.false_ne_true ((nextBit active zero).symm.trans (nextBit active one)))
    omega
  obtain ⟨_, seen, _⟩ := tied
  have late := noRead seen
  omega

end Deadline
end Pinwheel.Collective.Order
