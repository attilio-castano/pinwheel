import Pinwheel.Collective.Board

/-! Independent quad requests on a shared clock. The concrete scripts
use one byte each. A to D are connected after separate uploads. -/
namespace Pinwheel.Collective.Comparison
open Program.StreamingReady
open Pipeline

namespace Board

abbrev PinsFor := List Session.Pins
open Program.Streaming.BootPins (request transaction requestPins idlePin readPins)

def byte (x : BitVec 8) : List Bool := (List.range 8).map fun k => x.getLsbD (7 - k)

def start (seq count : BitVec 16) : PinsFor :=
  transaction (request 3 seq (1#16 ++ (count ++ 0#96)))

def bulk (op : BitVec 4) (seq offset ack : BitVec 16) (value : BitVec 64 := 0) : PinsFor :=
  let word := request op seq (65537#32 ++ (offset ++ (ack ++ value)))
  requestPins word ++ List.replicate 53 (idlePin 0) ++ readPins 0

def send (x : BitVec 8) := bulk 9 7 0 0 (x ++ 0#56)

def finish (seq : BitVec 16) := transaction (request 4 seq (65537#32 ++ 0#96))

def together : Nat → PinsFor → PinsFor → PinsFor → PinsFor → List Sample
  | 0, _, _, _, _ => []
  | n+1, a, b, c, d =>
    ⟨a.headD {}, b.headD {}, c.headD {}, d.headD {}⟩ ::
    together n a.tail b.tail c.tail d.tail

def opening (x y : BitVec 8) :=
  together 245 (start 6 8) (start 6 8) (start 3 1) [] ++
  together 248 (send x) (send y) [] (start 4 1)

def retrieval :=
  together 248 (bulk 8 8 8 0) (bulk 8 8 8 0) (bulk 8 4 0 0) (bulk 8 5 0 0)

def releaseAll :=
  together 248 (finish 9) (finish 9) (finish 5) (bulk 8 6 0 1) ++
  together 245 [] [] [] (finish 7)

def before (x y : BitVec 8) := (opening x y).take 337

def afterGO (x y : BitVec 8) := (opening x y).drop 337 ++ retrieval ++ releaseAll

def launchState (lt eq : Bool) (x y : BitVec 8) :=
  run lt eq (initial lt eq) (before x y)

def silent (s : Session.State 1) := s.core.phase == .free && s.host.code == 0 &&
  s.core.generation == 1 && s.core.transfer == 1 && !s.host.ready

def packet (lt eq : Bool) : States → List Sample → BitVec 208 → BitVec 208
  | _, [], out => out
  | s, h :: hs, out =>
    let next := advance lt eq s h
    let q := (supplied s h).gate
    let data := s.gate.host.miso (s.gate.hostInput false q)
    let word := if !q.csn && q.sck then out.extractLsb' 0 204 ++ data else out
    packet lt eq next hs word

def received (lt eq : Bool) (s : States) (x y : BitVec 8) :=
  packet lt eq (run lt eq s ((opening x y).drop 337)) retrieval 0

/-- Pre-edge response nibbles from EXCHANGE0 sequence 5. The 64-bit
RX field starts 32 bits down from the top. Its low bit is bit 112. -/
def reply (b : Bool) : BitVec 208 :=
  if b then 0x5a2000050000000000000001000100010000000002400a00c32d
  else 0x5a2000050000000000000000000100010000000002400a00864e

def crc (packet : BitVec 208) : BitVec 16 :=
  (List.range 52).foldl (fun acc k =>
    Program.Streaming.Host.crcNibble acc (packet.extractLsb' ((51-k)*4) 4)) 65535

theorem parsed : ∀ b, let w := reply b
    w.extractLsb' 176 32 = 0x5a200005 ∧ w.extractLsb' 112 64 = BitVec.ofNat 64 b.toNat ∧
    w.extractLsb' 80 32 = 65537 ∧ w.extractLsb' 48 32 = 0 ∧ w.extractLsb' 41 7 = 1 ∧
    w.extractLsb' 25 8 = 5 ∧ crc w = 0 := by decide +kernel

end Board
end Pinwheel.Collective.Comparison
