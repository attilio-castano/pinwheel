import Pinwheel.Collective.SingleBusRoles
import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Collective.BankPins

/-! Wire the ordinary Ready steps with the replay sampler. Input 1
floats high. The only connections on input 0 are from the six
drivers' first outputs, including the local one where present. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

def links (b : Board) (j : Port) : Bank.Pair Port :=
  ⟨(List.finRange 6).map fun i => ⟨i.castSucc,0,b.lag i.castSucc j⟩,[]⟩

def past (pads : Replay.Timeline Port Pins) (t d : Nat) (i : Port) :=
  if d ≤ t then pads i (t-d) else {}

def resolve (b : Board) (pads : Replay.Timeline Port Pins) (j : Port) (t : Nat) :=
  Bank.sample (links b j) (past pads t)

def levels (v : Bool) := BitVec.ofNat 2 (v.toNat + 2)

def pins (f : Table) (x : Address) (b : Board) (q : Pitch) : Replay.Timeline Port Pins :=
  fun i t => output (intent f x b q i t)

variable (f : Table) (x : Address) (b : Board) (q : Pitch) (i j : Port) (t d : Nat)

theorem causal (a c : Replay.Timeline Port Pins) (t : Nat) (eq : Replay.Through t a c)
    (j : Port) : resolve b a j t = resolve b c j t := by
  apply congrArg (Bank.sample (links b j))
  funext d i
  simp only [past,eq i (t-d) (Nat.sub_le t d)]

theorem unplugged : intent f x b q i 0 = false := by
  by_cases e : i.val < 5
  · have early : ∀ k : Port, 256 ≤ arm k q := by cases q <;> decide +kernel
    have pos := Nat.le_trans (early _) (separate x b i 0 q (by omega)).1
    simp [intent,e,pulse,show ¬ lead x b i q ≤ 0 by omega]
  rw [intent,if_neg e]
  have pos : 0 < q.beginAt := by cases q <;> decide
  split <;> simp [play,show ¬ origin x b q ≤ 0 by unfold origin; omega]

theorem lagged :
    (past (pins f x b q) t d i).enabled[0] = intent f x b q i (t-d) := by
  by_cases e : d ≤ t
  · rw [past,if_pos e,pins]
    cases intent f x b q i (t-d) <;> rfl
  rw [past,if_neg e,show t-d = 0 by omega,unplugged]
  rfl

theorem sampled : resolve b (pins f x b q) j t = levels (line b (intent f x b q) j t) := by
  have e : Bank.high (past (pins f x b q) t) (links b j).x = line b (intent f x b q) j t := by
    apply Bool.eq_iff_iff.mpr
    simp [Bank.high,links,line,List.all_eq_true,sinking,lagged]
  rw [resolve,Bank.sample,e]
  rfl

end Pinwheel.Collective.SingleBus
