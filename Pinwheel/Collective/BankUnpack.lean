import Pinwheel.Program.StreamingReadyCompile

/-! Read back the actual words offered to the chip. A field extraction
alone can silently discard a reserved bit. Check the complete re-encoding
against the original list before using the compiled image. -/
namespace Pinwheel.Collective.Bank

open Program.StreamingReady

def unpack (n : Nat) : Except String Instruction := do
  if n ≥ 2^64 then throw "Out of range word"
  let w := BitVec.ofNat 64 n
  let field := fun (i b : Nat) => BitVec.extractLsb' i b w
  let budget : Fin 256 := (field 54 8).toFin
  let limit : WaitLimit := if h : budget = 0 then .unbounded else .misses (budget.pred h)
  let g : Guard := {mask := field 50 2, expected := field 52 2, limit}
  -- Recompile and compare every bit, including the encoded guard budget.
  let c : Cell :=
    { lowDuration := (field 3 8).toFin
      highDuration := (field 11 8).toFin
      lowPins := ⟨field 19 3, field 22 3⟩
      highPins := ⟨field 25 3, field 28 3⟩
      txOutput := Fin.ofNat 3 (field 31 2).toNat
      rxInput := (field 33 1).toFin
      transmit := w.getLsbD 34
      receive := w.getLsbD 35
      lastLowLevels := field 36 3
      lastHighLevels := field 39 3
      txInvert := w.getLsbD 42
      txEnableMode := w.getLsbD 43
      lastLowEnabled := field 44 3
      lastHighEnabled := field 47 3 }
  match (field 0 3).toNat with
  | 0 => return .pulse c
  | 1 => return .stream c (if w.getLsbD 62 then some g else none)
  | 2 => return .halt
  | 3 => return .fault
  | 4 => return .driveWait c.lowPins g
  | _ => throw "Unknown opcode"

def readImage (words : List Nat) (idle : Pins) :
    Except String (Σ source, Compiled source idle) := do
  let source ← words.mapM unpack
  let image ← compile source idle
  unless image.words.map BitVec.toNat == words do throw "Different encoded words"
  return ⟨source, image⟩

end Pinwheel.Collective.Bank
