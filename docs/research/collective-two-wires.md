# Seven chips, two wires, two ways to compute one rule

Join [Cooperate](collective-fold.md) to
[Survive](collective-showcase.md#seven-device-comparison).
Keep the devices powered. Change the programs
over the ordinary quad ports. Keep every wire in
place through the whole experiment. Start from the images
already checked for these two acts.

## The experiment

Each of the first six devices has a bit. Ask
whether at least one of the first three **and**
one of the next three say yes. First install it
as one of the 2⁶⁴ lookup tables. Then specialize
to the [resident vote](collective-echo.md), with
the seventh proposal fixed to no. That same chip
should agree with the old lookup in the
fault-free case and the other six should learn
the answer too. Finally let the seventh proposal
vary and one voter misbehave. The earlier
lookup assumes honest senders throughout.

Can we do this *without changing even the
images* of either earlier design? The table
used one pulled-up wire, the vote two. Trace
what each program can actually observe at each
time, then ask which wires can preserve those
observations together. Prove a sufficiency
result all the way to the two installed
programs. Ask for a converse at a specified
observation boundary. Look for a wiring that
preserves the vote but loses the table.

Number ports from zero. Ports 0–2 drive only
A, 3–6 drive only B. All drive on output
zero, with all other outputs disconnected.
Try giving the table and the reader B on input
zero and A on input one. Give the other five
the opposite order. In the ballot the test
for both low should be indifferent to order.
For the table, the marker and the data need
to be visible on the *same* lane. Try every
three/four split and both pin orders at every
device. Keep the standard wiring for the
original demos and show the alternate wiring
explicitly.

Use independent fixed delay 0–2 on the table
with the same optional third tick on the
marker-to-reader path. For the vote start
with five LOW clocks, check honest delays
through three and require a common faulty
contribution at the first contact. Try the
same one-clock error in the lookup, its
repair, a specialization, a faulty intervention
on a split vote and the two unanimity cases
in one continuous trace. Count reconfiguration
as well as computation. Charge all host
frames, waiting time, data and clock lines.
In the presence of faults this is a digital
switch substituting one contribution, never
an electrical fault or a place to bypass
ordinary port checks.

## Limits and evidence

Fresh `two-*` or `show-two-*` attempts in
`build/collective`. Same proof and finite
comparison limits as the [language
study](collective-language.md#comparison-contract).
First pilot one continuous trial on connected
RTL. Check upload, tags, bus resolution at
every step, expected responses and deadlines
independently. Add negative controls and a
selected functional gate comparison if it works.
Use the [showcase](collective-showcase.md#short-path-to-test)
short limits, one million chip edges and ten
minutes per backend per comparison, at most
four simulators, one main workload at a time.
Keep the existing Lean bank's refusal to
change images mid-run. Distinguish installed
program theorems from evidence for the warm
host sequence. No claim about actual pin
timing. No change to the competition candidate.

## The six necessary paths

A WAIT for the first low consumes the samples
from arming through contact. A receive consumes
one sample. The seven programs together require

    0 → 1    1 → 2    2 → 3    3 → 5    4 → 6    5 → 6

on the receivers' first inputs. In each of
these windows only the indicated sender can
possibly be active. For any set of connections
the observed high bit is therefore

    (sender omitted) OR (original high bit).

This formula includes the case of delays through
three on the marker-to-reader path. To see why
each connection matters, use the low at contact,
or use the all-zero table for the final read.

[Support](../../Pinwheel/Collective/SingleBusSupport.lean)
proves `essential` in both directions. The
converse concerns these observations of the
specified transmissions for all rules. It
does not exclude computing some answers with
fewer connections or a different schedule.

[Roles](../../Pinwheel/Collective/SingleBusRoles.lean)
now uses just this contract. [Pins](../../Pinwheel/Collective/SingleBusPins.lean)
uses the ordinary bank sampler. Each driver may
reach at most one lane per receiver, keeping
the spare lane high at the final contact.
[Closed](../../Pinwheel/Collective/SingleBusClosed.lean)
proves the full result for every such wiring
that keeps the six paths on input zero.
On other clocks even a high input can become
low. The proof permits a different history
on both samplers.

Local `two-proof-01..04` and `show-check-two-01`.
The first joint import at 01 ran before the
object was ready. 01a checked both results
after the build. Standard axioms. The old
seven-case tour proof passed unchanged.
