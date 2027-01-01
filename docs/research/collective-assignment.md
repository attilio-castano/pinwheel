# Can two finish times solve a private assignment problem?

The [ranking experiment](collective-standings.md)
allows a selective silence until a member loses.
What if a listener could **lose repeatedly but
never retire**? Let it carry a private list of
service requirements, one per round. Try to
obtain the exact minimum total shortage and
minimum total absolute mismatch over *all*
assignments of offers to requirements, from
its two dates. No listener following the
successive winning words. No per-offer messages
addressed to that listener. Independent plans
run simultaneously. Compare with one central
machine following the wire and with sending
the same plan to that machine.

The reduction of a one-dimensional assignment
to sorting is standard. See
[Cuturi, Teboul and Vert](https://proceedings.neurips.cc/paper_files/paper/2019/file/d8c24ca8f23c562a5600876ca2a550ce-Paper.pdf#page=2).
The experiment concerns the realization and
observable costs. Use an independent proof for
integer levels and an independent assignment
solver on small cases.

## The proposed interaction

Continue with [the same duplex guard images](collective-reciprocity.md).
Select k distinct descending offers in d-bit keys
by running k rounds. Give duplicate providers
different low bits if each should count.
Identical keys still denote a *single* supply
unit. Reserve key 0 for missing supply.
One leading one gives the best level 1.
A zero followed by one gives level 2.
In general use one plus the number of leading
zeros, including level d+1 for an empty round.
This is ordinal coding. Consecutive integers
need not differ in level.

Give each listener one ordinary pair of guards
and one private TX.

1. Offer A in the load. Never drop there.
2. During a comparison always lose on B, like
   a port whose key is all zero. The listener
   can offer A or choose silence for each bit.
   Include one permanent A cover at comparisons,
   so these choices cannot affect either sample.
3. At retirement stay silent, with **both**
   drop masks clear. The listener will return
   from a late loss or stay live if no B arrived.
   Therefore it starts every round live. Real
   winners still retire. Keep their masks,
   priorities, marks and the policy meter.

Take a private plan p of k requested levels,
sorted best first, each from 1 through d.
In round j offer A only for the first p[j]
bits. Let s[j] be the actual winning level,
including d+1 for any missing unit. The local
state should allow entries through the first
winning one, inclusive, or the entire scan
if empty. Predict these results in clock units.
N = 1 + k(d+1). R is the number of relay hits,
D′ the unused detector credits computed from
the other clock.

    R − 1   = sum min(p[j], s[j])
    D′ − 1  = sum s[j]

The extra one in both equations comes from the
load. An empty round supplies the extra live
exit at retirement. This would make D′ − R
the best attainable total shortfall,
sum(p) − (R−1) the minimum excess and their
sum the minimum absolute mismatch. All three
objectives here use the first k units including
padding. For the shortage objective it should
also be optimal to choose the best k of any
larger supply. Absolute mismatch need not have
that property.

## What to try to disprove

* Monitor reports contaminate the sort, tag
  the common data pulses or leak during drain.
  Compare simultaneous observations and full
  shared-wire traces. Include a disabled port
  to keep the longest relevant drain unchanged.
* Empty rounds, duplicate keys, a false zero,
  an all-ones key, an unsorted demand plan,
  changed marker times and accidentally retiring
  the monitor should have distinguishable tests.
* A short elapsed run conceals a large upload.
  Measure cold edges, all host ports, commands,
  private bits, pin traffic, public traces and
  readout arithmetic.
* The comparison may be doing more than
  assignment. Try arbitrary binary masks on
  the listener and determine exactly what the
  one relay and its parity can implement.
  In particular try functions of counts above
  multiple thresholds.

## Limits

Start at `75d022cc` on the local investigation
branch. Keep one Lean thread during existing
replays. Use the same [local budget](collective-standings.md#limits-and-first-checks).
After the current runs, try exhaustive small
instances and a bounded set of larger cases,
up to two million live states in a partition.
Use `assignment-*` tags. Record the pin targets
before measuring. No change to the installed
instruction set, candidate, layout or external
services.
