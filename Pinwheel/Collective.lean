import Pinwheel.Collective.FlowDateWait
import Pinwheel.Collective.FlowDateWire

/-!
# Programs made of dates

Open `Pinwheel.Collective.Flow.Date`. A gate replies with the first date
absent from its inputs. Start with `code` for one gate, `complete` for the
exact causal functions of bounded output, and `delay` for allowing a
later answer. `safe` and `extend` give the corresponding pulse windows
under their stated bounds. These results need only Lean's Init library.

For the device implementation import `Pinwheel.Collective.FlowDateProbe`.
For the complete set of investigations import `PinwheelCollective`.
-/
