# Replacing a family of rates by a family of phases

The [limit on labeled deadlines](collective-deadlines.md#an-upper-limit-with-arbitrary-decoding)
needs different rates for the different cumulative counts.
Can a clock input make **all** the rates equal? Try
putting the label directly into the phase of that clock.
There is a price in sources, nets, start dates and setup.
The payload, waiting time and host expansion should drop
considerably. No new instruction.

## Prediction before testing

Start with m options and m jobs at dates 1,…,m. Each
team supplies its ready dates privately. Date m+1 means
never. Numbering options j from zero, give each a row
of m columns, **latest deadline first**. Write one TX
veto at column m−i if this team's date exceeds i.
Connect all TX pins to the same data wire. A slot
occupies four ticks and sends a veto on its first three.
Each team may shift by zero or one raw tick. This gives
the pointwise latest dates at either central tick.
After the payload each sender sinks continuously.

Let P=4m and t be the nominal first tick. Provide an
eligibility pulse for observer i at each

    t + Pj + 4(m−i) + 1.

Use two guard inputs. A pulse coinciding with a data
veto spends one credit. The first m pulses should
account for m−C_i vetoes where C_i is the number
ready by i. Give observer i **2m−i+1** credits and
stride four. After the payload every pulse spends a
credit. Its final hit is at row

    j = 2m−(i−C_i).

Use 3m strobe cycles. The first hit to finish is
at (2m−r,m−k) in row and column coordinates where
r is the minimum number to drop and k the latest
bottleneck from the matching theorem. At r=0, k=m
since m options are insufficient to give negative
shortage at m. Earliest time is lexicographic order.
The data determine how many rows the receiver waits.
The emitter's phase records which constraint binds.

A common four-tick guarded stream with one LOW and
one HIGH cycle has final fetch four clocks after
the hit. Allow independently up to one extra tick
on the eligibility and marker paths. The first
marker should therefore select **exactly three**
raw ticks, in one sponsor TX cell, for each result.
Return any conjunction of private policies indexed by
(r,k) with the same receiver as before. Use a fixed
schedule, no processor to form the address. Compare
moving a single option, changing correlations without
changing any sender histogram, and going out of margin.
Try omitting the output table entirely for a threshold.

### Local clocks

For m≤64 try an ordinary unguarded stream. Set LOW
cycles P−2, HIGH cycles one. Enable only the high
phase. START accepted at t−4i gives the first pulse
at the predicted date if the fetch and boundary cost
are as expected. Test two ways of finishing.

* Let pulses continue through all 3m rows so every
  observer has enough for any input. Release between
  pulses and at idle. This works even when a guard
  cannot itself count P raw clocks per credit.
* Stop the strobe after m+1 pulses. Keep it low at
  idle. Set the listening guard stride to P, with
  exactly one LOW cycle. Test whether all the
  subsequent matches and the fetch shift are
  predictable even on back-to-back vetoes. Pay
  attention to changing one-tick tap delays.

For larger m try factoring m=ab with coprime a,b.
Use an eligibility net that stays **high** only when
both active-low clocks release. Release one tick per
4a or 4b at the target residue. Try m=255=15·17
with 65,025 TX slots. Include every necessary pad
driver or isolation device. A separate emitter can
supply at most three electrically distinct copies.
Count all connections, credit widths and clocks,
including initialization and drain. Exact taps for
the factor clocks at first. Multiple possible pulses
or missing a pulse would defeat this method.

## Scope

Compare with the one-wire family of rates on the
same calendar inputs. Include deterministic serial
communication and sending all the private dates to
a collector. Try to lower bound the number of slots
for any one-way local representation that computes
the joint result by a wired veto. A phase that
labels a count might have other uses. Seek a
composition rule and the cost of adding this clock
inside a guard.

Use the [existing local limits](collective-protocols.md#initial-allocation).
Allow 20 minutes single-thread host checks, up to
100 million raw guard ticks, up to 50 million
combinatorial tests with 1.9 million live states
per partition. Try large dimensions symbolically
before spending clocks. Decide on source and pin
cases after the mathematical and host comparison.
Use fresh tags and preserve failures. No change to
the device, candidate or physical claims.

## What has to go down that wire?

Consider q independent encoders. They may be different
and each may inspect a team's **entire** private calendar.
The only observation is the OR of their fixed length
binary words. A decoder must return at least the minimum
number of drops. This includes a listener with a clock
or any number of clocks whose schedules were set in
advance. A host providing extra timings or a party seeing
feedback could break this model.

There is a chain of m² distinguishable steps. Raise
all dates from 1 to 2 one option at a time, then from
2 to 3, and so on. At the step where option j crosses
i, use a separate team to set every other date to i+1
and that one to i. Irrespective of all earlier steps,
taking the current step changes the minimum drops from
i−1 to i. Try assigning each successive step to a
different fresh party, with the rest at date one.
Even if that party changes ones into zeros, compare
the intermediate observation to that of the all-one
**calendar** with all neutral senders included. Can
one force an additional never-used bit per step?

For identical anonymous encoders the old words can
stay present indefinitely if there are enough parties.
For different encoders, try two fresh candidates per
step and keep copies of every neutral bit that was
previously covered. A bit supplied uniquely by a
neutral party can ruin the argument for that party
alone. Try a lower bound min(m²,⌊(q−1)/2⌋) with any
fixed public decoder. With coordinatewise monotone
encoders expect m² already at q=2. With unrestricted
feedback compare with binary search for every maximum,
using the same wire in both directions. Explore a
round hierarchy if the argument survives.

A [stronger argument](collective-rounds.md#the-matching-case)
uses the initially high bits themselves to pay for all
the neutral witnesses. It also suggests an adaptive
lower bound for other questions on the same offers.
