import Pinwheel.Timing.Attainment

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

-- Every parent has a smaller index. Removing the larger index until the
-- paths meet reaches the last shared clock node, including the virtual root.
private def common (parents : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  for _ in [0:a+b+1] do
    if x == y then return x
    if x > y then x := parents[x]! else y := parents[y]!
  return 0

private def record (g : Graph) (launch : Launch) (e : Endpoint)
    (arrival : Span) (previous : Option Result) : Option Result := do
  let shared ← lookup g.clocks (common g.parents launch.clock e.clock)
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

private def fast (g : Graph) (tracePins : List String := []) : IO (Array (Option Result)) := do
  let n := g.fanout.size
  let mut bounds := Array.replicate n (0 : Int)
  let mut sources : Array (Option Launch) := Array.replicate n none
  let mut edges := g.fanout.toList.flatten
  -- Check that the clock width cannot decrease along the unique parent chain.
  for i in [1:g.clocks.size] do
    let some a := lookup g.clocks g.parents[i]! | throw (IO.userError "missing parent")
    let some b := lookup g.clocks i | throw (IO.userError "missing clock")
    if a.hi - a.lo > b.hi - b.lo then throw (IO.userError "non-monotone clock spread")
  for launch in g.launches do
    let some clock := lookup g.clocks launch.clock | throw (IO.userError "floating launch")
    if sources[launch.vertex]!.isSome then throw (IO.userError "duplicate launch")
    sources := sources.setIfInBounds launch.vertex (some launch)
    bounds := bounds.setIfInBounds launch.vertex (clock.hi - clock.lo)
    edges := ⟨0, launch.vertex, clock.add ⟨launch.offset, launch.offset⟩⟩ :: edges
  let radius (v : Nat) : Int := bounds[v]?.getD 0
  let some early := Frontier.solve false radius n edges | throw (IO.userError "hold frontier rejected")
  let some late := Frontier.solve true radius n edges | throw (IO.userError "setup frontier rejected")
  unless Attainment.check false early edges && Attainment.check true late edges do
    throw (IO.userError "no witness path for a retained score")
  let index := if tracePins.isEmpty then #[] else Attainment.index n edges
  let mut scores : Array (Option Result) := Array.replicate n none
  for i in [0:n] do
    if let some e := g.endpoints[i]! then
      let some capture := lookup g.clocks e.clock | throw (IO.userError "missing capture")
      let score (l : Frontier.Label) (hold : Bool) : IO Point := do
        let some launch := sources[l.start]! | throw (IO.userError "unrecognized launch")
        let some shared := lookup g.clocks (common g.parents launch.clock e.clock)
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
      let credit (u : Nat) : Int := Id.run do
        let some launch := sources[u]?.join | return 0
        let some shared := lookup g.clocks (common g.parents launch.clock e.clock) | return 0
        return shared.hi - shared.lo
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
  IO.println "Checked path cones, independent extrema and common clock correction."

def main (args : List String) : IO Unit := do
  if args == ["--test"] then return ← selfTest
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
