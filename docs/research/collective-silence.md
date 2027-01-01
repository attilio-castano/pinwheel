# Can the first silence issue an instruction?

A continuation of [priority choices](collective-priority.md)
at `6dbc4629`. Suppose a test fixture can serve
one bank at a time. Pick the first bank requesting
service. In each of its lanes keep the first pending
job. The winners have to agree on a date. Each has
its own list of objections. Try to **run a program
selected by the first date no winner objects to**.
No winner list collected by a host. No read between
stages. Include an arbitrary fallback for failure.

## A conjecture with one extra site

The [language](collective-language.md) has two
places to wait. Represent a direct bit by ready
or A-held. Give an extra site the following
instructions, all written in advance.

1. Start ready. It can issue the seed pulse and
   optional screening votes. Stay ready during
   the winner selection. Offer and listen at B
   once to enter a B hold.
2. At each date, keep A. Keep B **only** if
   the date is disabled. Otherwise the winners
   who object to that date will themselves
   renew B. With no objections and no marker,
   the extra site wakes.
3. Give the extra site the same order throughout
   this scan. Offer A when ready and listen to A.
   A single A vote should occur, one slot **after**
   the first allowed and unopposed date. It puts
   the extra site on A hold for the rest of the
   scan. The next date can be contested in this
   very slot.
4. A listener wanting to retire on choice j
   listens to A one slot after j. Fresh listeners
   can thus receive an arbitrary direct register.
   Existing sites can filter their grants. Use a
   forced open, unopposed date after the list for
   the fallback and leave room for its echo.

The first sketch put objections at A and the echo
at B. Reversing them keeps every slot ordered and
allows the same ready/A interface throughout.
Compare the models. Can a helper with only two
distinguishable states at a boundary arrange the
same single pulse for an arbitrary input stream?

## Comparison before execution

Keep the [one-site cost and timing contract](collective-language.md#comparison-contract).
Use Lean and the existing raw and source models.
Inspect every vote, the winning and resulting sets,
the pulse date and both private charges. Include
consecutive openings, vetoes immediately after
a success, missing dates, no requesters, disabled
dates, single-bit changes, a no-echo control and
timing errors. Give the final mask to another
program. Check the public and local TX strings
independently. Keep the limited probes and register
tests on the existing plan. Price any further
connected runs separately after host results.

For p jobs and d dates give the controller the
request mask for free at its decoder. Let the
controller restrict invitations by independent
fields that can isolate any one job and restrict
the open dates to any singleton. Veto rows belong
to the jobs. Can even a single public feasibility
bit cost pd positions for a fixed calendar message?
Try beating this after charging the public clock
windows, uploads and release. Also compare against
an interactive controller with its own scheduler,
software already holding the calendars, and the
same decisions sent as ordinary messages. Keep
the lower bounds for choosing the jobs and for
accessing the calendar separate.

Use 8 banks by 4 lanes by 4 jobs as a worked
example. Consider doubling the priority width
in jobs and using 256 dates for a larger test
if the entire installation and timing fit.
A deadline, skew or high fan-out problem must
be shown even when the last RX bit looks right.
