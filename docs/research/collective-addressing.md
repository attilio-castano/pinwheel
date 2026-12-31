# Let the answer choose the next sample

Take [the team counter](collective-teams.md#can-the-count-address-another-partys-information).
Suppose the teams want to know if there will be money
for the number of plans they can staff. Sponsors have one
decision per price tier. Nobody needs to gather the sponsor
decisions, compute a number, then send that number out as
a new request. Index their votes by **date**. The counter's
own output chooses the date of a one-bit read.

## Contract for a table

Use u=3q for q roles, R=u+4. The ordinary scan of p plans
ends at E. Choose any predicate V on 0 through p. A data
line must have value V(j) on the three raw samples

    E + R j + 5,   E + R j + 6,   E + R j + 7.

This is the whole table interface. Values at other dates
are unconstrained. A short pulse and an entire waveform
can meet the same contract. Connecting two compliant
open-drain lines computes their pointwise conjunction.

* The counter F drives enables 111 during a veto, 010
  at rest and 000 when idle. Tap pin 0 as before for
  the first working plan. Pin 1 instead stays low right
  through recovery and all extra credits in the open
  tail. In particular it cannot flash high in a boundary,
  poll or final fetch.
* Issue START with one credit on an independent receiver
  at E+1. In a single guarded stream cell wait for input 1
  high and read input 0. These are the held pin and the
  table respectively. The first eligible raw time is E+3.
* When k plans work, F first polls successfully in the
  tail at E+d, d in {0,1}. Its last fetch is at E+Rk+d+4.
  Pin 1 first opens a tick later. Another independent
  current-or-previous tap puts the observed opening
  at one of the three dates for k. The two synchronizer
  stages of the receiver delay the event and the data
  equally.

### Checked in Lean

[The hold](../../Pinwheel/Collective/AddressTail.lean)
covers every tick from E+2 through the last fetch. The
[receiver](../../Pinwheel/Collective/AddressCapture.lean)
has an event two ticks after the raw opening, one bit in
the FIFO three ticks after, and reaches completed after
five. [Its export](../../Pinwheel/Collective/AddressExport.lean)
at any accepted RELEASE after the last fetch is exactly
that one bit. A valid initial ledger is required for that
statement. No liveness claim about an unresponsive host.

[The composition theorem](../../Pinwheel/Collective/AddressLookup.lean)
gives count, first working plan and V(k) in one run.
An observer timing the receiver can also infer k. There
is no confidentiality guarantee. The proof assumes the
executions, wiring, launches and table. It allows the
path delay to vary from one sample to the next within
the specified digital range. None of this establishes
electrical margins or speed on a board.
