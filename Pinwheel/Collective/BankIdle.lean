import Pinwheel.Program.StreamingReadyLoader

/-! Deselected clocks with released inputs before WRITE 0 preserve the loader and its check. -/
namespace Pinwheel.Collective.Bank

open Pinwheel.Program.StreamingReady
open Pinwheel.Program.Streaming.BootPins

variable (k : Nat) (xs : List Session.Pins)

theorem delayedSeed :
    Loader.seed (List.replicate k (idlePin 3) ++ xs) = Loader.seed xs := by
  induction k
  · rfl
  rename_i k ih
  exact ih

theorem delayedCheck (ws : List (BitVec 64)) (idle) :
    check ws idle initialControl 0 false (List.replicate k (idlePin 3) ++ xs) =
      check ws idle initialControl 0 false xs := by
  induction k
  · rfl
  rename_i k ih
  exact ih

end Pinwheel.Collective.Bank
