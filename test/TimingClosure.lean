import Pinwheel.Timing.Attainment
import Pinwheel.Timing.Calibration
import Pinwheel.Timing.Launch
import Pinwheel.Timing.Offset
import Pinwheel.Timing.Spillover
import Pinwheel.Timing.Envelope
import Pinwheel.Timing.Crossing

open Pinwheel.Timing.Closure
open Pinwheel.Timing.Propagation
open Pinwheel.Timing.Boundary

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def main : IO Unit := do
  let repairs : List Effect := [⟨3, 9⟩, ⟨5, 13⟩, ⟨4, 12⟩]
  let gain := Pinwheel.Timing.Offset.gain
  ensure (gain 8 repairs == 0 && gain 9 repairs == 3 && gain 12 repairs == 4 && gain 13 repairs == 5)
    "Only credit gains within the setup budget"
  -- The critical hold, earliest edge and latest edge can all differ.
  let c : Pinwheel.Timing.Launch.Channel := ⟨-5, 50, 11, [8], ⟨-7, 9⟩, [⟨-3, 12⟩]⟩
  ensure (c.window == ⟨-6, 38⟩) "independent launch samples"
  ensure (c.window.accepts ⟨-6, 38⟩ && !c.window.accepts ⟨-7, 38⟩ &&
    !c.window.accepts ⟨-6, 39⟩) "closed launch boundaries"
  -- Both observed endpoints meet zero. The second hold gain is
  -- too small to cover the first register's pre-route deficit.
  let family := Pinwheel.Timing.Calibration.jointLimits
    ⟨⟨-3, 5⟩, ⟨6, 1⟩⟩ [⟨⟨0, 7⟩, ⟨2, 2⟩⟩]
  ensure (family.peak == -1) "one effect cannot explain both edits"
  -- Early and late changes can reverse order. Charge 190 units at
  -- the endpoint and undo that potential in the setup check.
  let signed := Pinwheel.Timing.Spillover.step ⟨400, 600⟩ ⟨300, 390⟩
    (Pinwheel.Timing.Spillover.credit true 200 120) 0 190
  let limits : Pinwheel.Timing.Clock.Constraints := ⟨20000, 250, 5, 20⟩
  let d := Pinwheel.Timing.Spillover.difference limits limits 190
  let paired := Pinwheel.Timing.Spillover.slack d ⟨0, 0⟩ signed ⟨0, 0⟩
  ensure (signed == ⟨100, 100⟩ && paired.hold == 100 && paired.setup == 90)
    "path change relative to the predicted speedup"
  ensure (Pinwheel.Timing.Spillover.cover ⟨100, 120⟩ ⟨90, 92⟩ == ⟨-28, -10⟩)
    "clock difference enclosure"
  -- Actual critical endpoint of the protected 8×4 at 6, 7 and 8 percent.
  let line : Pinwheel.Timing.Sensitivity.Triple := ⟨837094360, 108595520, -619903320⟩
  ensure (line.atRate 14 100 == 660568240 && line.atRate 15 100 == -67930600 &&
    line.atRate 14 100 == line.upper 14 100) "hold limit between 7.14 and 7.15 percent"
  let changing : Pinwheel.Timing.Sensitivity.Triple := ⟨8, 4, -1⟩
  ensure (changing.atRate 40 100 == 200 && changing.upper 40 100 == 240)
    "a change of critical path can separate the bounds"
  -- 4−4t and 5−6t cross halfway. The envelope reaches zero at 5/6,
  -- strictly later than the chord's 4/5.
  let line1 : Pinwheel.Timing.Sensitivity.Triple := ⟨8, 4, 0⟩
  let other : Pinwheel.Timing.Sensitivity.Triple := ⟨11, 5, -1⟩
  let edge := fun n d => min (line1.atRate n d) (other.atRate n d)
  let atBoundary := fun n d => Pinwheel.Timing.Crossing.boundary [⟨4, edge n d⟩]
  ensure (!atBoundary 4 5 && atBoundary 5 6 && !atBoundary 6 7 &&
    !Pinwheel.Timing.Crossing.boundary [⟨4, 0⟩, ⟨1, -1⟩]) "exact crossing with changing winner"
  -- Stock interface at 20 ns, in fs. The display of the input-5
  -- hold query on the original chip rounds to 3.598778 ns.
  let stock : Budget := ⟨20000000, 250000, 4000000, 4000000, 4000000, 4000000⟩
  let early := { stock with minInput := 200000, minOutput := 200000 }
  let ui := worst ⟨3598778, 14000000⟩ [⟨3659314, 13266343⟩]
  -- Two distinct controlling paths, using rounded measured margins.
  let control : Pinwheel.Timing.Envelope.Row := ⟨⟨false, false⟩, ⟨15150, 11758201⟩⟩
  let window := Pinwheel.Timing.Envelope.joint stock early control
    [⟨⟨false, false⟩, ⟨92000, 434360⟩⟩]
  ensure (window.maxUncertainty == 265150 && window.minCycle == 19315640)
    "separate hold ceiling and setup period floor"
  ensure (window.ceiling stock.period 15000 == 250150 && window.ceiling 19500000 0 == 184360)
    "active limit changes at a shorter period"
  let impossible := Pinwheel.Timing.Envelope.joint stock early control [⟨⟨true, false⟩, ui⟩]
  ensure (impossible.ceiling 40000000 0 == 48778) "long period cannot recover early input hold"
  ensure (requiredInput ui false stock early 0 == 401222) "earliest admissible input"
  ensure (shift ui (difference ⟨true, false⟩ stock early) == ⟨-201222, 13266343⟩)
    "distinguish input hold from setup"
  ensure (shift ui (difference ⟨false, false⟩ stock early) == ui) "internal path uses no I/O delay"
  ensure (shift ui (difference ⟨true, true⟩ stock early) == ⟨-4001222, 13266343⟩)
    "include both port budgets on feedthrough"
  let slower := { early with period := 250000000, uncertainty := 300000 }
  ensure (shift ui (difference ⟨false, true⟩ stock slower) == ⟨-251222, 243216343⟩)
    "period affects setup, uncertainty affects both"
  let tree := #[7, 0, 1, 1, 2, 3, 2]
  let common := Pinwheel.Timing.Ancestry.common tree
  ensure (common 6 5 == 1 && common 6 4 == 2 && common 0 4 == 0 && common 5 5 == 5) "clock ancestry"
  let checkTree := Pinwheel.Timing.Ancestry.valid tree
  ensure (checkTree #[0, 2, 3, 4, 5, 5, 5] && !checkTree #[0, 2, 3, 4, 5, 3, 5] &&
    !checkTree #[1, 2, 3, 4, 5, 5, 5]) "clock credit bounds"
  -- Fast hold and slow setup need not come from the same path or corner.
  let fast : Margin := ⟨-1745, 15200000⟩
  let slow : Margin := ⟨371303, 12289289⟩
  let window := joint 1000 fast [slow]
  ensure (window == ⟨2745, 12288289⟩ && joint 1000 slow [fast] == window) "corner intersection"
  ensure (window.accepts ⟨2745, 12288289⟩) "inclusive boundaries"
  ensure (!window.accepts ⟨2744, 20000⟩) "hold short by 1 fs"
  ensure (!window.accepts ⟨2745, 12288290⟩) "setup short by 1 fs"
  let good : Effect := ⟨20000, 100000⟩
  ensure (window.choose id [⟨2000, 4000⟩, good, ⟨30000, 90000⟩] == some good) "preference"
  ensure ((joint 0 fast [⟨5000, 1700⟩]).choose id [good, ⟨1700, 1700⟩] == none) "empty interval"
  -- Selected path (10, −5), bypass (4, 6), with a 20-unit probe.
  let probe := Pinwheel.Timing.Cut.forecast ⟨4, -5⟩ ⟨10, -14⟩ 20
  ensure (probe 3 7 == ⟨4, 2⟩ && probe 8 15 == ⟨2, 6⟩) "both controlling paths switch"
  ensure (probe 0 0 == ⟨4, -5⟩ && probe 20 20 == ⟨-10, 6⟩) "inclusive cut bounds"
  let loop : HoldPath Nat := ⟨4, 4, -14009⟩
  let cross : HoldPath Nat := ⟨4, 5, -14009⟩
  let phase := fun i : Nat => if i == 4 then (15000 : Int) else 0
  ensure (loop.rephase phase == -14009 && cross.rephase phase == 991) "same versus different clocks"
  let graph : List Arc := [⟨0, 1, ⟨10, 18⟩⟩, ⟨0, 2, ⟨7, 32⟩⟩, ⟨1, 3, ⟨-1, 5⟩⟩, ⟨2, 3, ⟨6, 7⟩⟩]
  let some table := propagate 5 graph | throw (IO.userError "rejected ordered graph")
  ensure (lookup table 3 == some ⟨9, 39⟩ && lookup table 4 == none) "diverging extrema and no path"
  ensure (!check graph (table.setIfInBounds 3 (some ⟨10, 39⟩))) "hidden earliest path"
  ensure (!check graph (table.setIfInBounds 3 (some ⟨9, 38⟩))) "hidden latest path"
  ensure (!check graph (table.setIfInBounds 2 none)) "missing intermediate label"
  ensure ((propagate 5 graph.reverse).isNone && (propagate 3 graph).isNone) "lost reachability"
  let bounds : Pinwheel.Timing.Clock.Constraints := ⟨20000, 250, -20, 80⟩
  let capture : Span := ⟨500, 612⟩
  let shared : Span := ⟨300, 400⟩
  ensure (Pinwheel.Timing.Clock.margin bounds ⟨705, 900⟩ capture shared == ⟨-37, 19370⟩)
    "partial shared clock correction"
  ensure (Pinwheel.Timing.Clock.margin bounds (capture.add ⟨231, 500⟩) capture capture ==
    ⟨1, 19170⟩) "a shared leaf clock cancels"
  let radius := fun v : Nat => if v == 1 then (10 : Int) else 0
  let some front := Pinwheel.Timing.Frontier.solve false radius 4 graph
    | throw (IO.userError "invalid frontier")
  let damaged := front.setIfInBounds 3 [⟨1, 9⟩]
  ensure (!Pinwheel.Timing.Frontier.check false radius damaged graph)
    "a 10-unit clock spread can overcome a four-unit lead"
  ensure (Pinwheel.Timing.Frontier.check false (fun _ => 4) damaged graph)
    "an inclusive bound covers a tie"
  ensure (!Pinwheel.Timing.Frontier.check true radius damaged graph)
    "a hold certificate cannot certify setup"
  let spurious := front.setIfInBounds 3 [⟨1, 0⟩, ⟨2, 13⟩]
  ensure (Pinwheel.Timing.Frontier.check false radius spurious graph)
    "coverage alone permits a pessimistic estimate"
  ensure (Pinwheel.Timing.Attainment.check false front graph &&
    !Pinwheel.Timing.Attainment.check false spurious graph) "fabricated earlier arrival"
  let valid := Pinwheel.Timing.Attainment.minimum (Pinwheel.Timing.Frontier.row front 3) radius (-14)
  ensure (valid 2 (-1) && !valid 1 (-1) && !valid 1 5 && !valid 2 0) "critical path, launch and slack"
  IO.println "Timing windows, feasibility, skew, propagation and damaged certificates passed."
