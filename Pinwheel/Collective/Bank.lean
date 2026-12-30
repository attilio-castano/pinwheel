import Pinwheel.Program.StreamingReadyLoader

/-! A composition rule for clocked public-port replays. Drivers
can have different integral delays. Every input is resolved before
any participant takes the current edge. Unclocked ports hold state. The proof concerns the
sampled-ready session model with a fixed, uploaded image per port. -/
namespace Pinwheel.Collective.Bank

open Program.StreamingReady

structure Tap (ι : Type) where
  chip : ι
  pin : Fin 3
  delay : Nat := 0

abbrev Line (ι : Type) := List (Tap ι)

structure Pair (ι : Type) where
  x : Line ι
  y : Line ι

variable {ι : Type}

def high (get : Nat → ι → Pins) (xs : Line ι) : Bool :=
  xs.all fun tap => !(get tap.delay tap.chip).enabled.getLsbD tap.pin.val

def sample (w : Pair ι) (get : Nat → ι → Pins) : BitVec 2 :=
  BitVec.ofNat 2 ((high get w.x).toNat + 2*(high get w.y).toNat)

def advance (p : Program) (s : Session.State 1) (host : Session.Pins)
    (raw : BitVec 2) := s.step p false {host with rawInputs := raw}

structure Circuit (ι : Type) where
  start : ι → Session.State 1
  program : ι → Program
  host : Nat → ι → Session.Pins
  wire : ι → Pair ι
  edge : Nat → ι → Bool := fun _ _ => true

abbrev History (ι : Type) := Nat → ι → Session.State 1

def driven (s : History ι) (t d : Nat) (i : ι) : Pins :=
  if d ≤ t then (s (t-d) i).core.pins else {}

def resolve (c : Circuit ι) (s : History ι) (t : Nat) (i : ι) :=
  sample (c.wire i) (driven s t)

structure Replay (c : Circuit ι) (n : Nat) (raw : Nat → ι → BitVec 2) (s : History ι) : Prop where
  start : s 0 = c.start
  step : ∀ t < n, ∀ i, s (t+1) i =
    if c.edge t i then advance (c.program i) (s t i) (c.host t i) (raw t i) else s t i

def Connected (c : Circuit ι) (n : Nat) (s : History ι) := Replay c n (resolve c s) s

variable {n t : Nat} {c : Circuit ι} {x y : History ι}

theorem Replay.join {raw : Nat → ι → BitVec 2}
    (r : Replay c n raw x) (eq : ∀ t < n, ∀ i, c.edge t i → raw t i = resolve c x t i) :
    Connected c n x := by
  refine ⟨r.start, ?_⟩
  intro t bound i
  rw [r.step _ bound]
  by_cases edge : c.edge t i <;> simp [edge, eq, bound]

theorem Connected.unique (a : Connected c n x) (b : Connected c n y)
    (through : t ≤ n) : x t = y t := by
  induction t using Nat.strongRecOn
  rename_i t ih
  cases t
  · exact a.start.trans b.start.symm
  rename_i t
  have same : driven x t = driven y t := by
    funext d i
    unfold driven
    rw [ih (t-d) (by omega) (by omega)]
  funext i
  rw [a.step _ (by omega), b.step _ (by omega), resolve, resolve, same, ih t (by omega) (by omega)]

/-- It is enough to validate the resolved inputs of the partitioned
histories against their own outputs. The drivers need not be copied
from the reference. -/
theorem equivalent {raw : Nat → ι → BitVec 2}
    (cut : Replay c n raw x) (whole : Connected c n y)
    (eq : ∀ t < n, ∀ i, c.edge t i → raw t i = resolve c x t i)
    (through : t ≤ n) : x t = y t := by
  exact (cut.join eq).unique whole through

end Pinwheel.Collective.Bank
