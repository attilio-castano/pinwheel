# Can all four timing states be read at once?

The [adapter](collective-language.md#the-price-of-an-adapter)
criterion works for direct registers. For more
general interfaces we know [how to separate two
local phases](collective-language.md#the-first-contact-and-the-missing-state).
The questions can interfere. One experiment may
eliminate a distinction needed by the next.

## The price to test

Start with n arbitrary source phases. Permit two
fresh sites per source plus a ready pilot. A fresh
site has no private knowledge of its source.
Permit fixed code only. The public A and B votes
are the only path between sites. Try to finish
in 2n+3 split slots, with direct outputs determining
**every** entering phase up to the necessary
identification of 6 with 7. Count the pilot, every
receiver and every reserved credit. No claim that
these prices are optimal. Compare two bits per input
as a width bound and test the smaller input alphabet
of a caller that only promises the three holds.

Try these instructions. The pilot offers A until
the exceptional slot. In each sweep, cell i offers
B at its own index only.

1. On the first sweep, record B on copy one.
   Release B on an A pulse addressed to copy one.
   That copy should be ready iff the source was
   ready. Old B holds now enter the electorate.
2. On the second sweep both copies listen to B.
   The first copy can only do this if previously
   released. The second should record whether the
   source **can now vote**.
3. Send B without A or an A marker. Let nobody
   listen. Test what happens to original A holds
   at 4 versus 5. Use an A pulse against the data
   while B clears to read the result of all three
   tests together.

Check this in Lean for arbitrary width. Prove what
then follows for an arbitrary fixed continuation.
Separate exact phases from the three-hold stage
interface. Price the same experiment with no offered
pulse at A in the first sweep. Try removing an
observation or moving a release. Use the existing
[comparison contract](collective-language.md#comparison-contract).
No extra connected runs planned here.

## The exceptional slot is a read instruction

It works on every width. Here is the direct output
in the order **original, first copy, second copy**.
One means ready. Zero means an A hold.

| Incoming phase | Original | First | Second |
| --- | ---: | ---: | ---: |
| Ready | 0 | 1 | 1 |
| 4 | 0 | 0 | 0 |
| 5 | 1 | 0 | 0 |
| 6 or 7 | 0 | 0 | 1 |

The first copy records “ready now”, the second
“ready after B is released”. The original asks
“was I held at 5?” The pilot ends ready.

[Capture.sweep](../../Pinwheel/Collective/FlowSweepPhase.lean)
keeps an actual A pulse active, which preserves 4
and 5 separately. A marker alone could make both 5.
During the second sweep, the first copy listens too.
It can enter B exactly if it was released in the
first sweep. A first copy of a source originally on
B is held at 4 and cannot switch.

The single pulse with no A renewal was the bad
case in [the three-state rule](collective-language.md#the-first-contact-and-the-missing-state).
Nobody asks to listen at B. At phase 5 the old
detector still supplies its own low at tick 6,
so it catches the B pulse. At 4 it has stopped
in time to miss it. The old B sources have already
released. The two saved copies survive this step
because a B pulse renews B holds.

The final A against the three data sites with
simultaneous B release converts just this B set
to direct ones. [Capture.code and capture](../../Pinwheel/Collective/FlowReadPhase.lean)
prove the table and the equality criterion for
the full vector. Their [intermediate interface](../../Pinwheel/Collective/FlowRaw.lean)
retains all four classes. The three-hold contract
alone cannot support this conversion. Each guard
needs at most 2n+3 credits for the active word,
plus provision for its continuation and the tail.
The pilot offers in **every slot**. Local
`flow-proof-243..245`, standard axioms.

## All fixed continuations

For each history x give n sources the phases s(x).
The fresh sites and pilot start ready. Let f(x) be
any desired direct output on the 3n+1 sites. Give
the continuation **only** those starting phases,
with common duration and common code. Then

    some fixed word produces f
      iff equal vectors after identifying 6 and 7 imply equal f.

The necessity follows by carrying equality of
the four classes through arbitrary simultaneous
offers and contacts. In fact the reports also
agree, by [report_synced](../../Pinwheel/Collective/FlowAlign.lean).
For sufficiency first run the two sweeps and three
pulses. Route the register adapter over those same
sites. There is a [named adapter](../../Pinwheel/Collective/FlowNamed.lean)
for every list containing each role exactly once.
[Capture.complete and iff_any](../../Pinwheel/Collective/FlowAllPhases.lean)
prove the result for arbitrary history types. The
common upper bound is

    2n + 3 + 5 × Periodic.limit(3n + 1).

The first summand is the read. The exponentially
costly second summand is one possible computation
on the results. A short continuation can instead
work on the three columns directly. For example,
each old copy can propose a still-pending job and
the last column can veto a repeat. No inverse
lookup is required to read “was the phase 5?”.

This interface is **stronger at entry** than
[Stage](collective-language.md#the-price-of-an-adapter).
Code with that coarser contract must also work
if 4 is replaced by 5. A release with no A vote
before capture can lose exactly this information.
All statements here concern the mathematical word
under the specified pulse layout. They do not
imply that a long word meets hardware limits, or
that the required timing is tolerant of a shifted
edge. Local `flow-proof-246..247`, standard axioms.
