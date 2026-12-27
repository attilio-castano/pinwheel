import Pinwheel.Timing.Attainment
import Pinwheel.Timing.Boundary

/-! Native timing graph replay. By default check both coverage and path
attainment on the launch frontiers. An optional exhaustive mode checks
each launch's forward cone separately. The file adapter, graph coverage,
clock ancestry and correspondence with OpenSTA remain executable checks.
All input times are integers in one common unit. -/

open Pinwheel.Timing Pinwheel.Timing.Propagation

private structure Launch where
  vertex : Nat
  name : String
  clock : Nat
  offset : Int

private structure Endpoint where
  name : String
  edge : Nat
  clock : Nat
  checks : Clock.Constraints

private structure Graph where
  clocks : Table
  parents : Array Nat
  fanout : Array (List Arc)
  launches : Array Launch
  endpoints : Array (Option Endpoint)
  count : Nat

private def nat (s : String) : IO Nat :=
  match s.toNat? with
  | some i => pure i
  | none => throw (IO.userError s!"expected an index, got {s}")

private def num (s : String) : IO Int :=
  match s.toInt? with
  | some i => pure i
  | none => throw (IO.userError s!"expected a delay, got {s}")

private def readGraph (path : String) : IO Graph := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "missing graph")
  let ["graph", nclk, ndata, period, uncertainty] := header.splitOn "\t"
    | throw (IO.userError "bad graph header")
  let c ← nat nclk
  let n ← nat ndata
  if c < 2 || n < 2 then throw (IO.userError "empty graph")
  let period ← num period
  let uncertainty ← num uncertainty
  let mut parents := Array.replicate c c
  let mut clockEdges := #[]
  let mut fanout : Array (List Arc) := Array.replicate n []
  let mut launches := #[]
  let mut endpoints : Array (Option Endpoint) := Array.replicate n none
  let mut count := 0
  for line in lines[1:] do
    match line.splitOn "\t" with
    | ["l", v, name, clk, offset] =>
      let dst ← nat v
      let ref ← nat clk
      if dst == 0 || dst >= n || ref >= c then throw (IO.userError "bad launch")
      launches := launches.push (⟨dst, name, ref, ← num offset⟩ : Launch)
    | [kind, src, dst, lo, hi] =>
      let s ← nat src
      let d ← nat dst
      let arc : Arc := ⟨s, d, ⟨← num lo, ← num hi⟩⟩
      if s >= d || arc.delay.lo > arc.delay.hi then throw (IO.userError "bad arc")
      if kind == "c" && d < c && parents[d]? == some c then
        parents := parents.setIfInBounds d s
        clockEdges := clockEdges.push arc
      else if kind == "a" && s > 0 && d < n then
        fanout := fanout.modify s (arc :: ·)
      else throw (IO.userError "invalid graph or clock reconvergence")
    | ["e", v, name, edge, clk, hold, setup] =>
      let src ← nat v
      let ref ← nat clk
      let polarity ← nat edge
      if src == 0 || src >= n || ref >= c || polarity > 1 || endpoints[src]!.isSome then
        throw (IO.userError "bad endpoint")
      let checks : Clock.Constraints := ⟨period, uncertainty, ← num hold, ← num setup⟩
      endpoints := endpoints.setIfInBounds src (some ⟨name, polarity, ref, checks⟩)
      count := count + 1
    | _ => throw (IO.userError s!"malformed row {line}")
  let some clocks := propagate c clockEdges.toList | throw (IO.userError "clock check failed")
  if clocks.any (·.isNone) || launches.isEmpty || count == 0 then throw (IO.userError "incomplete graph")
  return ⟨clocks, parents, fanout, launches, endpoints, count⟩


private structure Point where
  slack : Int
  start : String
  correction : Int
  vertex : Nat

private structure Result where
  hold : Point
  setup : Point
  paths : Nat

private def earlier (a b : Point) : Point :=
  if a.slack ≤ b.slack then a else b

private def record (g : Graph) (launch : Launch) (e : Endpoint)
    (arrival : Span) (previous : Option Result) : Option Result := do
  let shared ← lookup g.clocks (Ancestry.common g.parents launch.clock e.clock)
  let capture ← lookup g.clocks e.clock
  let slack := Clock.margin e.checks arrival capture shared
  let score := fun t => (⟨t, launch.name, shared.hi - shared.lo, launch.vertex⟩ : Point)
  match previous with
  | none => return ⟨score slack.hold, score slack.setup, 1⟩
  | some p =>
    return ⟨earlier p.hold (score slack.hold), earlier p.setup (score slack.setup), p.paths + 1⟩

private def solve (g : Graph) : IO (Array (Option Result)) := do
  let n := g.fanout.size
  let mut scores : Array (Option Result) := Array.replicate n none
  let mut times : Table := (Array.replicate n none).setIfInBounds 0 (some ⟨0, 0⟩)
  let mut seen := Array.replicate n 0
  let mut stamp := 0
  for launch in g.launches do
    stamp := stamp + 1
    let mut cone := #[launch.vertex]
    let mut head := 0
    while head < cone.size do
      let u := cone[head]!
      head := head + 1
      for arc in g.fanout[u]! do
        if seen[arc.dst]! != stamp then
          seen := seen.setIfInBounds arc.dst stamp
          cone := cone.push arc.dst
    let some clock := lookup g.clocks launch.clock | throw (IO.userError "floating clock")
    let start : Arc := ⟨0, launch.vertex, clock.add ⟨launch.offset, launch.offset⟩⟩
    times := relax times start
    let mut arcs := [start]
    for u in cone.qsort (· < ·) do
      for arc in g.fanout[u]! do
        times := relax times arc
        arcs := arc :: arcs
    if !check arcs times then throw (IO.userError s!"rejected arrival labels from {launch.name}")
    for u in cone do
      if let some endpoint := g.endpoints[u]! then
        let some arrival := lookup times u | throw (IO.userError "missing arrival")
        let result := record g launch endpoint arrival scores[u]!
        scores := scores.setIfInBounds u result
      times := times.setIfInBounds u none
  return scores

private def tracePoint (late : Bool) (t : Frontier.Labels) (idx : Attainment.Index)
    (v : Nat) (e : Endpoint) (capture : Span) (p : Point) : IO Unit := do
  let k := Attainment.offset late e.checks capture
  let cost := p.slack - p.correction - k
  let some path := Attainment.path? late t idx v ⟨p.vertex, cost⟩
    | throw (IO.userError "cannot recover critical path")
  let mode := if late then "setup" else "hold"
  IO.eprintln s!"path\t{e.name}\t{e.edge}\t{mode}\t{p.start}\t{p.slack}\t{p.correction}\t{k}\t{v}"
  for a in path do
    IO.eprintln s!"arc\t{a.src}\t{a.dst}\t{a.delay.lo}\t{a.delay.hi}"

private def fast (g : Graph) (tracePins : List String := []) (subset := false) :
    IO (Array (Option Result)) := do
  let n := g.fanout.size
  let mut sources : Array (Option Launch) := Array.replicate n none
  let mut edges := g.fanout.toList.flatten
  let widths := g.clocks.map fun s => (s.map fun a => a.hi - a.lo).getD 0
  if g.clocks.any Option.isNone || !Ancestry.valid g.parents widths then
    throw (IO.userError "missing clock or non-monotone spread")
  for launch in g.launches do
    let some clock := lookup g.clocks launch.clock | throw (IO.userError "floating launch")
    if sources[launch.vertex]!.isSome then throw (IO.userError "duplicate launch")
    sources := sources.setIfInBounds launch.vertex (some launch)
    edges := ⟨0, launch.vertex, clock.add ⟨launch.offset, launch.offset⟩⟩ :: edges
  let leaf (v : Nat) := (sources[v]?.join.map Launch.clock).getD 0
  let radius (v : Nat) : Int := Ancestry.width widths (leaf v)
  let some early := Frontier.solve false radius n edges | throw (IO.userError "hold frontier rejected")
  let some late := Frontier.solve true radius n edges | throw (IO.userError "setup frontier rejected")
  unless Attainment.check false early edges && Attainment.check true late edges do
    throw (IO.userError "no witness path for a retained score")
  let index := if tracePins.isEmpty then #[] else Attainment.index n edges
  let mut scores : Array (Option Result) := Array.replicate n none
  for i in [0:n] do
    if let some e := g.endpoints[i]! then
      if subset && (Frontier.row early i).isEmpty && (Frontier.row late i).isEmpty then
        continue
      let some capture := lookup g.clocks e.clock | throw (IO.userError "missing capture")
      let score (l : Frontier.Label) (hold : Bool) : IO Point := do
        let some launch := sources[l.start]! | throw (IO.userError "unrecognized launch")
        let some shared := lookup g.clocks (Ancestry.common g.parents launch.clock e.clock)
          | throw (IO.userError "missing shared clock")
        let width := shared.hi - shared.lo
        if width < 0 || width > radius l.start then throw (IO.userError "correction out of bounds")
        let time := if hold then l.cost else -l.cost
        let m := Clock.margin e.checks ⟨time, time⟩ capture shared
        return ⟨if hold then m.hold else m.setup, launch.name, width, launch.vertex⟩
      let a :: more := Frontier.row early i | throw (IO.userError "no early arrival")
      let b :: later := Frontier.row late i | throw (IO.userError "no late arrival")
      let mut h ← score a true
      for l in more do h := earlier h (← score l true)
      let mut s ← score b false
      for l in later do s := earlier s (← score l false)
      let credit := Attainment.credit g.parents widths leaf e.clock
      let test (isLate : Bool) (table : Frontier.Labels) (p : Point) :=
        Attainment.minimum (Frontier.row table i) credit (Attainment.offset isLate e.checks capture)
          p.vertex p.slack && credit p.vertex == p.correction
      unless test false early h && test true late s do
        throw (IO.userError s!"unwitnessed timing minimum for {e.name}")
      if tracePins.contains e.name then
        tracePoint false early index i e capture h
        tracePoint true late index i e capture s
      scores := scores.setIfInBounds i (some ⟨h, s, more.length + later.length + 2⟩)
  return scores

private def unitsPerFs : Int := 100000

private def stock : Boundary.Budget :=
  let ns := unitsPerFs * 1000000
  ⟨20 * ns, ns / 4, 4 * ns, 4 * ns, 4 * ns, 4 * ns⟩

private structure Limit where
  m : Closure.Margin
  hPin : String
  hStart : String
  sPin : String
  sStart : String
  count : Nat

private def addLimit (e : Endpoint) (r : Result) (old : Option Limit) : Limit :=
  let m : Closure.Margin := ⟨r.hold.slack, r.setup.slack⟩
  let pin := s!"{e.name}@{e.edge}"
  match old with
  | none => ⟨m, pin, r.hold.start, pin, r.setup.start, 1⟩
  | some a =>
    let h := a.m.hold ≤ m.hold
    let s := a.m.setup ≤ m.setup
    ⟨Boundary.combine a.m m, if h then a.hPin else pin, if h then a.hStart else r.hold.start,
      if s then a.sPin else pin, if s then a.sStart else r.setup.start, a.count + 1⟩

/-- File times use the graph scale. Arguments use femtoseconds. Return
integer graph units so that even a fraction of a femtosecond is visible. -/
private def budget (input : String) (params : List String) : IO Unit := do
  let [p, u, i, j, o, q] ← params.mapM num
    | throw (IO.userError "expected six budget parameters in fs")
  if p ≤ 0 || u < 0 || i > j || o > q then throw (IO.userError "invalid timing budget")
  let next : Boundary.Budget :=
    ⟨p * unitsPerFs, u * unitsPerFs, i * unitsPerFs, j * unitsPerFs, o * unitsPerFs, q * unitsPerFs⟩
  let lines ← IO.FS.lines input
  if lines.isEmpty then throw (IO.userError "no path classes")
  for line in lines do
    let [corner, group, dest, count, h, hp, hs, s, sp, ss] := line.splitOn "\t"
      | throw (IO.userError "bad class record")
    if (← nat count) == 0 || (dest != "register" && dest != "port") then
      throw (IO.userError "empty or unknown path class")
    let kind : Boundary.Class := ⟨group != "internal", dest == "port"⟩
    let base : Closure.Margin := ⟨← num h, ← num s⟩
    let r := Boundary.shift base (Boundary.difference kind stock next)
    let limit := if kind.fromPort then
      toString (Boundary.requiredInput base kind.toPort stock next 0) else "-"
    IO.println s!"{corner}\t{group}\t{dest}\t{count}\t{r.hold}\t{hp}\t{hs}\t{r.setup}\t{sp}\t{ss}\t{limit}"

/-- Separate launches before pruning. A losing external source could be
critical after changing its arrival budget. Missing rows in a class
mean no path from those particular sources. -/
private def partitioned (g : Graph) : IO Unit := do
  let source := fun (l : Launch) => if l.clock == 0 then l.name else "internal"
  let groups := (g.launches.toList.map source).eraseDups
  for start in g.launches do
    unless start.offset == (if start.clock == 0 then stock.minInput else 0) do
      throw (IO.userError "expected stock input offset")
  let mut combined : Array (Option Result) := Array.replicate g.fanout.size none
  for group in groups do
    let selected := g.launches.filter fun l => source l == group
    let scores ← fast {g with launches := selected} [] true
    let mut limits : Std.HashMap String Limit := {}
    for i in [0:g.endpoints.size] do
      if let some e := g.endpoints[i]! then
        if let some result := scores[i]! then
          unless e.checks.period == stock.period && e.checks.uncertainty == stock.uncertainty &&
              (e.clock != 0 || (e.checks.hold == -stock.minOutput && e.checks.setup == stock.maxOutput)) do
            throw (IO.userError "expected stock checks")
          combined := combined.modify i fun old =>
            match old with
            | none => some result
            | some a => some ⟨earlier a.hold result.hold, earlier a.setup result.setup, a.paths + result.paths⟩
          let dest := if e.clock == 0 then "port" else "register"
          limits := limits.insert dest (addLimit e result limits[dest]?)
          let point := fun (p : Point) => s!"{p.slack}\t{p.start}"
          IO.println s!"{group}\t{dest}\t{e.name}\t{e.edge}\t{point result.hold}\t{point result.setup}"
    for dest in ["register", "port"] do
      if let some a := limits[dest]? then
        let h := s!"{a.m.hold}\t{a.hPin}\t{a.hStart}"
        let s := s!"{a.m.setup}\t{a.sPin}\t{a.sStart}"
        IO.eprintln s!"{group}\t{dest}\t{a.count}\t{h}\t{s}"
  let full ← fast g
  for i in [0:g.endpoints.size] do
    let slack (r : Result) := (r.hold.slack, r.setup.slack)
    unless combined[i]!.map slack == full[i]!.map slack do
      throw (IO.userError s!"partition missed a minimum at {i}")

private def selfTest : IO Unit := do
  -- Launch 1 shares only the trunk. The second shares the clock leaf.
  -- The critical launch changes when common path pessimism is removed.
  let some clocks := propagate 4 [⟨0, 1, ⟨5, 12⟩⟩, ⟨1, 2, ⟨8, 20⟩⟩, ⟨1, 3, ⟨10, 25⟩⟩]
    | throw (IO.userError "clock traversal")
  let sink : Endpoint := ⟨"d", 1, 3, ⟨200, 5, -1, 10⟩⟩
  let g : Graph := ⟨clocks, #[4, 0, 1, 1],
    #[[], [⟨1, 3, ⟨22, 25⟩⟩, ⟨1, 3, ⟨24, 28⟩⟩], [⟨2, 3, ⟨9, 60⟩⟩], [⟨3, 4, ⟨2, 8⟩⟩], []],
    #[⟨1, "q1", 2, 0⟩, ⟨2, "q2", 3, 0⟩], #[none, none, none, none, some sink], 1⟩
  let scores ← solve g
  let some r := scores[4]! | throw (IO.userError "unreachable test")
  let some f := (← fast g)[4]! | throw (IO.userError "lost pruned test")
  unless f.hold.slack == r.hold.slack && f.setup.slack == r.setup.slack do
    throw (IO.userError "frontier and exhaustive results disagree")
  unless r.paths == 2 && r.hold.slack == 3 && r.hold.start == "q1" && r.hold.correction == 7 &&
      r.setup.slack == 117 && r.setup.start == "q2" && r.setup.correction == 22 do
    throw (IO.userError s!"bad common clock correction: {r.hold.slack} {r.setup.slack}")
  let some a := (← fast {g with launches := g.launches.extract 0 1} [] true)[4]!
    | throw (IO.userError "lost first launch")
  let some b := (← fast {g with launches := g.launches.extract 1 2} [] true)[4]!
    | throw (IO.userError "lost second launch")
  let merged := addLimit sink b (some (addLimit sink a none))
  unless merged.m == ⟨3, 117⟩ && merged.hStart == "q1" && merged.sStart == "q2" && merged.count == 2 do
    throw (IO.userError "incorrect boundary aggregation")
  IO.println "Checked path cones, boundary groups, independent extrema and common clock correction."

def main (args : List String) : IO Unit := do
  if args == ["--test"] then return ← selfTest
  if let "--budget" :: file :: params := args then return ← budget file params
  if let ["--partition", file] := args then return ← partitioned (← readGraph file)
  let exhaustive := args.head? == some "--exhaustive"
  let path :: pins := if exhaustive then args.drop 1 else args
    | throw (IO.userError "usage: timing_graph [--exhaustive] GRAPH.tsv [PIN ...]")
  if exhaustive && !pins.isEmpty then throw (IO.userError "use the frontier to trace paths")
  let g ← readGraph path
  let scores ← if exhaustive then solve g else fast g pins
  let mut count := 0
  for i in [0:g.endpoints.size] do
    if let some e := g.endpoints[i]! then
      let some r := scores[i]! | throw (IO.userError s!"unreachable endpoint {e.name}")
      let point := fun (p : Point) => s!"{p.slack}\t{p.start}\t{p.correction}"
      IO.println s!"{e.name}\t{e.edge}\t{point r.hold}\t{point r.setup}\t{r.paths}"
      count := count + 1
  if count != g.count then throw (IO.userError "lost endpoint")
