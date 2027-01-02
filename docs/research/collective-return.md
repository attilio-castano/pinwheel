# Can a date select a later instruction?

Jan 2. At `bc4e8b65` we can publish a detector's
remaining credits as a pulse, turn several pulses
into a [new date](collective-dates.md) and read
one bit. The missing operation is the reverse. Can
a result carried by time enter a scheduled
[Flow program](collective-language.md), even
if nobody knows when the pulse will arrive?

## A candidate connection with the existing slot clock

Use the **second** program's offer strobe. It is
high at 0 and 2 in each twelve-tick slot. On the
other pin put the earlier replies, one low pulse
per date. Try two modes of a single one-credit
stream. Match clock high and line low to import
the first pulse. Match clock high and line high
to import the first missing pulse. Align the first
strobe tick partway through each date. Require
both ticks to agree about its presence, and bound
the number of slots until the first match. What
is the sharp uncertainty budget? Can we do better
when we only want the first hole? Try arbitrary
nonnegative integral wire delays in range and a
one-tick shift on the clock itself. Check whether
no pulse or a wrong clock can lead to silent errors.

On the target slot, the first strobe tick at zero
should match. We cannot use the usual relay's
pulse at 4 and 5. It also fires while arming and
is only one tick long on the last hit. Try a
`drive_wait` with zero mask immediately after
the stream. Its low should arrive at **5 and 6**.
With both markers retained and no delay, only
the bit at 6 is new. With one tick of extra
delay the low should arrive at **6 and 7**.
Both schedules would have exactly the effect of
adding a B vote, on the entire public waveform.
Test the necessity of the markers and the bound.
Follow it from a real Raw pin through START to
the last fetch. Use the ordinary program and
meter as the consumer, without a synthetic
participant emitting the answer. All installers
must remain independent of that answer.

## Try it on an actual disagreement

Take the [two schedulers](collective-cover.md).
Use one passive listener for each job to record
when it has any grant. With both markers kept,
the remaining credits should indicate the job
index, or the end of the list for no grant. The
first hole should then select the highest priority
job that neither provider covered. Include an
extra slot at the end for the all-covered case.

Challenge the price of this route. Have each
provider **retire the winner at its own vote**
and also retire its blocked neighbors as usual.
Each winner should publish the time of its
grant. A blocked neighbor will publish that
same date. Repetitions would cost nothing at the
receiving guard. Ignore the dates of sites that
retired before the first job, and ask for the
first missing date. Can we omit every passive
site and preserve the complete stream of grant
decisions? State what this costs in final state.
Look for counterexamples to using the same
device for a different class of continuations.

The second program can offer the selected job
to a group of standby crews with private
availability schedules. Try a distributed
lookup, then another priority allocation.
Contrast with saving the entire set of gaps
and using it directly. Compare a CPU that sees
the data, polling or exchanging the two lists,
handing the date to a host, running the two
programs separately and doing the work in one
longer program. Price data placement, time to
the vote, time to release, host traffic, extra
devices, public and private wires and timing
assumptions. The useful test is whether a fixed
connected installation can implement the whole
chain. Also look for a case where the idea loses.

## Comparison

Use the [same contract and small comparison limits](collective-language.md#comparison-contract).
Continue one proof thread during the calendar
replay. Test the new use of the strobe in Lean,
against concrete pulse traces and clocked programs.
Check all small marker settings and integral
delays. Decide connected comparisons separately
after pricing and the source pilot. Use fresh
local receipts and preserve failing runs.
Keep the running driver and candidate intact.
