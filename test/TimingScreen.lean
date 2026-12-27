import Pinwheel.Timing.Closure

/-! The host authenticates OpenSTA logs and transposes the rectangular
case matrix. This executable only needs margins in integer femtoseconds
and a finite ordered catalogue. It has no CAD or PDK dependency. -/
open Pinwheel.Timing.Closure

private structure Choice where
  name : String
  effect : Effect

private def number (s : String) : IO Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw (IO.userError s!"expected signed integer femtoseconds, got {s}")

private def catalogue (path : String) : IO (List Choice) := do
  let mut cells := #[]
  for line in ← IO.FS.lines path do
    let [name, lo, hi] := line.splitOn "\t" | throw (IO.userError "bad option")
    let early ← number lo
    let late ← number hi
    if name.isEmpty || name == "none" || early > late || cells.any (·.name == name) then
      throw (IO.userError "duplicate or invalid option")
    cells := cells.push ({name, effect := ⟨early, late⟩} : Choice)
  if cells.isEmpty then throw (IO.userError "empty catalogue")
  return cells.toList

private def screen (line : String) (count guard : Nat) (cells : List Choice) : IO String := do
  let name :: fields := line.splitOn "\t" | throw (IO.userError "empty endpoint")
  if name.isEmpty || fields.length != count then throw (IO.userError s!"bad case count for {name}")
  let mut cases := #[]
  for field in fields do
    let [hold, setup] := field.splitOn "," | throw (IO.userError "expected hold,setup")
    cases := cases.push (⟨← number hold, ← number setup⟩ : Margin)
  let first :: rest := cases.toList | throw (IO.userError "missing cases")
  let w := joint guard first rest
  let choice := (w.choose Choice.effect cells).map (·.name) |>.getD "none"
  return s!"{name}\t{w.need}\t{w.room}\t{choice}"

def main (args : List String) : IO Unit := do
  let [source, options, guardText] := args
    | throw (IO.userError "usage: timing_screen MATRIX.tsv OPTIONS.tsv GUARD_FS")
  let some guard := guardText.toNat? | throw (IO.userError "expected nonnegative guard")
  let cells ← catalogue options
  let lines ← IO.FS.lines source
  let some header := lines[0]? | throw (IO.userError "empty matrix")
  let "endpoint" :: names := header.splitOn "\t" | throw (IO.userError "invalid matrix header")
  if names.isEmpty || names.any (·.isEmpty) || names.eraseDups != names || lines.size < 2 then
    throw (IO.userError "missing or repeated case or empty matrix")
  let mut seen : Std.HashSet String := {}
  for line in lines[1:] do
    let key := (line.splitOn "\t").headD ""
    if seen.contains key then throw (IO.userError s!"duplicate endpoint {key}")
    seen := seen.insert key
    IO.println (← screen line names.length guard cells)
