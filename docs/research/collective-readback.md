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

### Is this space actually writable and durable?

The read takes arbitrary starting phases. Try to
produce all four classes **independently** at n
sites from a cold register. Give each site only
its own two bits. Try three rounds of A, B, A in
which everybody ready makes an offer. The pilot
should not be needed for loading. Show what goes
wrong in two rounds.

Then keep the data for some positive number of
additional slots. No new information in the
later commands. How many words can still be told
apart? With a pilot expect 4ⁿ for arbitrary n.
For a **closed** population, conjecture

    4ⁿ − 3ⁿ + 2ⁿ.

The all-held part of the cube has 3ⁿ points. When
no site can make an offer, an early hold at 4 and
an early hold at 5 meet after the next slot.
Only their coarse class can survive. Try a single
retention command repeated arbitrarily often, and
compare equality of all possible closed continuations
with this storage bound. Keep the distinction between
a fresh site wired in in advance and a population
with no other source of pulses. Use the same limits
including a separate charge for each slot of waiting.

### Three offers suffice to write the full space

Give everybody the same instruction, offer A, then B,
then A while free. Renew both holds throughout.
The requested phase determines the private listening
pattern.

| Value | Listen |
| --- | --- |
| Ready | Never |
| 4 | Last A |
| 5 | First A |
| 6 or 7 | B |

A site can rely on its **own** offer when it needs
one. The middle step has no A, moving every 4 to 5.
The last step places new 4s beside them.
[Capture.writes](../../Pinwheel/Collective/FlowPaintPhase.lean)
works from all ready, with arbitrary inputs at the
other sites. `minimum` gives a matching lower bound
whenever one 4 and one 5 are both wanted. In two
slots from ready, a 5 requires silence at the second A
and a 4 requires a vote there. No pilot or compulsory
pulse is needed for the three-slot load.

### A sharp storage bound for the closed population

Fix who may speak, and allow an arbitrary continuation
on those sites. Compare the **remaining** report,
including all votes, both bills and the final three
holds. Ignore all observations from before this cut.

[Capture.quotient](../../Pinwheel/Collective/FlowRetain.lean)
characterizes exact equivalence.

* With a ready site, keep the four classes everywhere.
  The empty continuation observes the three holds.
  One B pulse against no listeners with no markers
  distinguishes 4 and 5. Even if we allow no outside
  speaker, asking everyone guarantees this pulse.
* If nobody is ready, **just the three holds suffice**.
  With no real vote, both phases 4 and 5 take the same
  next phase, whatever their listeners. All later
  timing, votes and charges agree. The only choices
  at each site in this case are A and B.

One uniform operation preserves everything that can
survive. Everybody ready offers A. Nobody listens.
Keep both markers. When at least one site is ready
the real A pulse maintains 4 and 5 separately.
Otherwise the A marker turns 4 into 5. This operation
is idempotent on the four classes and can be iterated
for any positive number of slots. Waiting costs one
relay hit per ready site and one detector hit per held
site per slot. Installation, drift limits and finite
credits remain constraints.

[Capture.exact and canonical](../../Pinwheel/Collective/FlowStorage.lean)
count one representative per class by splitting off
the no-speaker part of the cube. With n sites there
are exactly

    4ⁿ − 3ⁿ + 2ⁿ

possible classes. The same bound applies to **any**
common positive-length waiting program before later
access to the four classes. When everyone is held,
distinguishing 4 and 5 is already impossible after
the very first transition. The retention command
attains the bound. A ready pilot during the wait
maintains all 4ⁿ inputs. For eight data sites this
is 59,231 versus 65,536, paying for a ninth site.
The counts concern states, not replies returned in
one slot or an unrestricted register compiler on
a closed population. `flow-proof-248..250`, standard
axioms.

This suggests a small change to test on a future
board. Permit a **forced A at tick 4** during waits,
with no listeners, even with no ready sender. A
marker at tick 5 alone cannot do this. The current
timing contract treats the former as a real vote,
so one must also account for any observation at
that instant. A preinstalled pilot already provides
that behavior. No device or hardware change is
assumed in these proofs.

### Try lending the pilot job to the receivers

At `db8fa99e`, keep the same two sweeps and three
pulses. Can we remove the dedicated pilot and its
ports? On a sweep ask second copy i to make the
A offer on date i, before it could have listened.
Require distinct dates. The release between sweeps
has a ready second copy whenever n is positive.

The exceptional B pulse is harder. Let all second
copies make that offer. In any case that actually
needs it, an original A hold, its second copy should
still be free. If no vote arrives, account for every
difference in the state and costs. A similar test
applies at the final A vote. Compare final registers,
all public words and charges. Do not claim that this
preserves intermediate observations or drain dates
without checking them. Try using the same fresh sites
through loading and waiting. Use the comparison
limits above.

### Share the pilot's job

[Capture.lend](../../Pinwheel/Collective/FlowLend.lean)
uses the order **offer, then listen**. On date i the
second copy can still speak for sure. Later holds
cannot affect that vote. The middle pulse releases
the first B records. Every second copy is still ready.

[Capture.reduced](../../Pinwheel/Collective/FlowNoPilot.lean)
proves that a missing B pulse cannot matter to the
remaining **register**. Only a source at 5 can need
that pulse, and then its own second copy must be free.
After this step no 4 or 5 is left. If the final A vote
is missing, no data site is ready to take it either.
The public votes need not match. In particular a
single ready input exhausts the second copy and the
B vote disappears. The last A can also recruit many
senders. No blanket savings in relay credits follow.

[Capture.wrap](../../Pinwheel/Collective/FlowPhaseSession.lean)
checks a complete schedule on **3n sites** for
n positive, every source addressed once. Load in
three slots, wait t slots with a guaranteed speaker
among the copies, read in 2n+3. The cold prefix pays
for alignment before the sensitive B interaction.
The unused pilot coordinate in the specification is
absent from the physical group. The proof includes
it as a constant when expressing the output with the
same table as above. This result concerns the register
after the read. Use the exact four-class interface
inside it. `flow-proof-251..254`, standard axioms.

### A pin demonstration and a sharper width test

Try a load that sets the final A listener on
**both** early inputs. When it was held by the
first A, the last listener should be irrelevant.
Now changing only the first A listener bit
selects 4 or 5. Test for the same seen votes and
coarse holds at the read boundary, different
final register, different selected bit after the
read and exactly one changed payload bit. Erase
one A vote in the wait as a control. Check the
full read against direct evaluation and the
independent raw machine, then decide a connected
budget with the [calendar](collective-silence.md).

There is still a gap between two direct bits
needed per phase and three sites used here.
Search all fixed schedules on just **two sites**
with one arbitrary input and one ready receiver.
Are all four values readable together into these
two bits? Keep a separate result for one extra
pilot forced to stay ready. Use the four classes
and distinct images of all four initial states
as the search space. Count complete transitions
and keep the comparison limits above. If there
is an obstruction, see whether it scales. The
output has to be directly usable without an
external interpreter.
