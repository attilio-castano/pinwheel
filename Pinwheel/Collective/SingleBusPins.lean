import Pinwheel.Collective.SingleBusRoles
import Pinwheel.Collective.ReplayCircuit
import Pinwheel.Collective.BankPins

/-! Wire the ordinary Ready steps with the replay sampler. Check
connections at the instructions that consume them. A given output
can be visible on at most one input of the same receiver. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

structure Wiring where
  front : Reach
  back : Reach
  keep : Keeps front
  single : ∀ i j, front i j → back i j = false

def one : Wiring where
  front i _ := decide (i.val < 6)
  back _ _ := false
  keep _ h := decide_eq_true (Nat.lt_succ_of_le h)
  single _ _ _ := rfl

def taps (b : Board) (j : Port) (path : Reach) : Bank.Line Port :=
  ((List.finRange 7).filter (fun i => path i j)).map (fun i => ⟨i,0,b.lag i j⟩)

def links (b : Board) (j : Port) (w : Wiring := one) : Bank.Pair Port :=
  ⟨taps b j w.front,taps b j w.back⟩

def past (pads : Replay.Timeline Port Pins) (t d : Nat) (i : Port) :=
  if d ≤ t then pads i (t-d) else {}

def resolve (b : Board) (w : Wiring) (pads : Replay.Timeline Port Pins) (j : Port) (t : Nat) :=
  Bank.sample (links b j w) (past pads t)

def levels (v : Bool) := BitVec.ofNat 2 (v.toNat + 2)

def pins (f : Table) (x : Address) (b : Board) (q : Pitch) : Replay.Timeline Port Pins :=
  fun i t => output (intent f x b q i t)

variable (f : Table) (x : Address) (b : Board) (q : Pitch) (w : Wiring) (i j : Port) (t d : Nat)

theorem causal (a c : Replay.Timeline Port Pins) (t : Nat) (eq : Replay.Through t a c)
    (j : Port) : resolve b w a j t = resolve b w c j t := by
  apply congrArg (Bank.sample (links b j w))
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

theorem sampled (path : Reach) :
    Bank.high (past (pins f x b q) t) (taps b j path) =
      observe path b (intent f x b q) j t := by
  apply Bool.eq_iff_iff.mpr
  simp [Bank.high,taps,observe,List.all_eq_true,sinking,lagged]
  grind

theorem primary :
    (resolve b w (pins f x b q) j t)[0] = observe w.front b (intent f x b q) j t := by
  rw [resolve,Bank.sample,links]
  simp only [sampled]
  exact (by decide +kernel : ∀ v u : Bool, (BitVec.ofNat 2 (v.toNat + 2*u.toNat))[0] = v) _ _

theorem delivered :
    resolve b w (pins f x b q) 6 (sample x b q) = levels (f (boardBit b x q)) := by
  have used : w.front 5 6 = true := w.keep 5 (by decide)
  have clear := w.single 5 6 used
  simp [resolve,Bank.sample,links,sampled,onData,used,clear,levels]

end Pinwheel.Collective.SingleBus
