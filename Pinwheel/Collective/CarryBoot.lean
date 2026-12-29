import Pinwheel.Collective.CarryLink
import Pinwheel.Collective.Quad

/-! Two cold byte additions, including independent program uploads,
the launch and the readout of all nine output bits. -/
namespace Pinwheel.Collective.Carry.Cold

open Program.StreamingReady Comparison.Board
open Program.Streaming.BootPins (idlePin)

def chips : Port → Device
  | .left | .right => ⟨_, _, source⟩
  | .flag => ⟨_, _, helper⟩
  | .gate => ⟨_, _, reader⟩

def wire (pins : Port → Pins) (host : Sample) : Sample :=
  let g := line (pins .flag) (pins .gate)
  let x := line (pins .left) (pins .right)
  four fun p => {host.get p with rawInputs := match p with
    | .flag => BitVec.ofBool g ++ BitVec.ofBool x
    | _ => 0#1 ++ BitVec.ofBool g}

def board : Quad.Harness := ⟨chips, wire⟩

def little (x : BitVec 8) := ((List.range 8).map x.getLsbD) ++ [false]

def pack (bits : List Bool) : BitVec 64 :=
  (bits ++ [false]).foldl (fun w b => (w <<< 1) ||| BitVec.ofNat 64 b.toNat) 0

def data (bits : List Bool) : PinsFor :=
  start 4 63 ++ bulk 10 5 0 0 (pack bits) ++ List.replicate 419 (idlePin 0) ++ finish 6

def counter : PinsFor :=
  start 4 36 ++ List.replicate 667 (idlePin 0) ++ finish 5

def result : PinsFor :=
  List.replicate 493 (idlePin 0) ++ start 4 9 ++ List.replicate 102 (idlePin 0) ++
    bulk 8 5 0 0 ++ bulk 8 6 0 9 ++ finish 7

def clocks (x y : BitVec 8) :=
  together 1581 (data ((little x).flatMap left)) (data ((little y).flatMap right))
    counter result

def script (x y : BitVec 8) : Quad.Script :=
  ⟨(clocks x y).take 1088, (clocks x y).drop 1088⟩

/-- The host shifts the nine bits out in order, first received bit
at position 120. This result is least significant bit first. -/
def parse (w : BitVec 208) := number ((List.range 9).map fun i => w.getLsbD (120-i))

def Good (x y : BitVec 8) (w : BitVec 208) : Prop :=
  w.extractLsb' 176 32 = 0x5a200005 ∧ w.extractLsb' 121 55 = 0 ∧
  w.extractLsb' 80 32 = 65537 ∧ w.extractLsb' 48 32 = 0 ∧ w.extractLsb' 41 7 = 9 ∧
  w.extractLsb' 25 8 = 5 ∧ crc w = 0 ∧ parse w = x.toNat + y.toNat
deriving Decidable

def Sum (x y : BitVec 8) (startup : Packages) : Prop :=
  ∃ reply, Quad.Returns board (script x y) reply startup ∧ Good x y reply

def mixed : BitVec 208 := 0x5a20000500000000000000c6000100010000000012400a00fdf2
def overflow : BitVec 208 := 0x5a2000050000000000000001000100010000000012400a00d88a

theorem decoded : Good 108 90 mixed ∧ Good 255 1 overflow := by decide +kernel

end Pinwheel.Collective.Carry.Cold
