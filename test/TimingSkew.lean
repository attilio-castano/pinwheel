import Pinwheel.Timing.UsefulSkew

/-! Read a bounded system of whole-tick difference constraints. The
host maps the reference clock to zero. A failed consistency check
without a contradiction needs an independent witness. -/
open Pinwheel.Timing.UsefulSkew

private def regression : IO Unit := do
  let edges := [Edge.mk 2 1 (-3), Edge.mk 1 0 (-8), Edge.mk 0 2 11]
  let t := schedule edges 3 3
  unless t == #[0, 8, 11] && accepts edges t do
    throw (IO.userError "expected least solution")
  let bad := Edge.mk 0 2 10 :: edges
  unless !accepts bad t && phase (schedule bad 3 3) 0 > 0 do
    throw (IO.userError "missed reference conflict")
  let loop := [Edge.mk 1 2 1, Edge.mk 2 1 (-2)]
  unless !accepts loop (schedule loop 3 3) && !accepts edges (schedule edges 3 1) do
    throw (IO.userError "unresolved cycle or truncated schedule accepted")

def main (args : List String) : IO Unit := do
  if args == ["--test"] then
    regression
    return
  let [n, path] := args | throw (IO.userError "usage: timing_skew vertex-count constraints.tsv")
  let some size := n.toNat? | throw (IO.userError "expected a vertex count")
  unless 0 < size && size ≤ 8192 do throw (IO.userError "invalid vertex count")
  let mut rows := #[]
  for line in ← IO.FS.lines path do
    let [a, b, h] := line.splitOn "\t" | throw (IO.userError "expected source, target and ticks")
    let some i := a.toNat? | throw (IO.userError "invalid source")
    let some j := b.toNat? | throw (IO.userError "invalid target")
    let some slack := h.toInt? | throw (IO.userError "invalid tick budget")
    unless i < size && j < size do throw (IO.userError "unknown clock vertex")
    rows := rows.push (Edge.mk i j slack)
  if rows.isEmpty then throw (IO.userError "empty clock constraints")
  let edges := rows.toList
  let plan := schedule edges size size
  if accepts edges plan then
    IO.println "least"
    for i in [:plan.size] do IO.println s!"{i}\t{plan[i]!}"
  else
    IO.println (if phase plan 0 > 0 then "conflict" else "unchecked")
