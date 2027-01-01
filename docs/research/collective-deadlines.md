# Matching by listening at different rates

Can the factorization in [the spectrum](collective-spectrum.md)
turn into a protocol with no inversion step? Compare with
[Hall by allocation](collective-hall.md) and [looking up a
sponsor's decision](collective-addressing.md). Here no device
assigns a single slot. No host supplies the number of unmet
requests. Try letting the **first** marker choose a private
rule for dealing with a shortfall.

## Prediction before testing

There are m jobs due at successive deadlines, n options
and many teams. A job can use any option ready by its due
date. No two jobs may use one option. Each team gives a
private ready date for each option, including a code for
too late. Everyone must be ready. No participant knows
all the dates. The question is how many jobs must be dropped
for the others to fit. In a second version also identify
the latest bottleneck. Compare identical private histograms
on each sender and the same set of deadlines. Change only
which dates go with which options.

Let the deadlines be d_i = D−m+i for i=1,…,m, D≤64.
Use dates from d_1 through D+1. Encode date g by g
vetoes followed by opens in a frame of width W=2D+1.
All TX packets use the same four-clock cells. Superposition
selects the latest date per option. There is one observer
per deadline with stride 4d_i. Assume D≥2m+1. One more
observer at d_0 is a reference.

Each observer hits once if the option is ready, twice if
late. This includes the reference which always hits twice.
The tail clears after the second hit. Write C_i for the
number of options ready by deadline i, with C_0=0. The
predicted minimum number to drop is

    r = max(0, max_i (i − C_i)).

Every prefix needs at least this much relief at its worst
point. Drop the first r jobs and try matching the rest
in order. The receivers should compute this number without
reporting a sorted vector or constructing the assignment.

### Using rates as labels

Write q_i=i−C_i. Allow an integer offset t_i (t_0=0)
per observer, chosen independently of the input. Try to
put its final fetch, relative to first data, at

    4(nW + Q + 1 − s_i) + δ,    s_i = d_i q_i − t_i.

Here Q≥Dm and δ is the minimum TX skew, zero or one.
Set h=floor((Q+t_i)/d_i)+1, credits 2n−i+h and LOW
cycle count 4(d_i h−Q−t_i)−3. Check readiness at the
first data, the drain and the representable HIGH and LOW.
Connect only the final markers to a shared wire, each
allowed an additional current-or-previous tap. The first
low should select the largest s_i. The reference supplies
score zero.

With all t_i=0, if D>floor(m²/4), expect a unique
decoding of **both** a positive shortage r and the latest
i attaining it. For r≥1, only i≥r can attain r. Its
smallest score is d_r r. The largest possible for r−1
is D(r−1). The difference is D−r(m−r). At fixed
positive r the scores increase with i. Try m=15,D=57,
then seek a collision at m=16,D=64. Ask whether other
offsets can improve that limit with the same labeling.

### When only the count matters

Let t_i = max(0,floor(i²/4)−d_i+1). Try m=22,D=64.
For labels to give independently ordered integer ranges
for different shortages need

    t_j ≥ t_i + i(j−i) − d_j + 1       (i < j)
    0 ≤ t_j ≤ d_j−1.

For the first inequality compare a shortage of i at i
with i−1 at j. Try a longest path computation for the
least offsets. If the conditions work the whole number
should be recovered, with ties permitted within a single
shortage. With m=23 the inequality at i=11, j=23
appears impossible even at D=64. Determine carefully
which code class this rules out. Independent separation
may be stronger than necessary on realizable calendars.

### Return a decision

The marker is both the result and the trigger for a table
read. Let private sponsors supply binary policies indexed
by the shortage and, where available, the bottleneck.
Issue the schedules in advance. One four-tick TX slot
per integer score, with a three-tick veto, should cover
uncertain raw sample dates. Try returning the conjunction
of all corresponding policies in a single RX bit. The
observer timing might expose more than this bit.
Include the true cost of encoding, padding and clocking
the table. Compare simple contingency limits represented
by a single timed transition. A diagnostic timestamp
still needs an external reader to be a number in memory.

## Scope

First compare exact matching, score intervals, predictions
from the actual raw wave and the returned bit on the host.
Include a test of the representability bounds, an input
with identical private marginals and changed correlations,
and an out-of-margin failure. Seek proofs independent of
the scans. Compare with sending the dates to a collector,
with individual threshold queries and with the existing
allocation protocol. Hold the aggregate, demand, number
of senders, deadline precision, feedback and host costs
explicit. A shorter internal proof does not establish
a speedup over a processor doing a sort.

Use the [usual limits](collective-protocols.md#initial-allocation),
20 minutes single-thread host enumeration, at most
1.9 million live states per partition, 100 million raw
observer ticks and 50 million integer label checks.
Decide on public cases only after that comparison.
This uses the existing device and the digital model.

### Credit and timing boundary

Try Q as small as the greatest possible score, since then
every observer has at least 2n+1 credits. Check this **hit**
bound even if the coarser whole-input duration bound in
[synchronized](../../Pinwheel/Collective/CadenceTogether.lean)
would fail. Do not weaken the spare-credit requirement.
Test sponsor timing at 4(nW+Q+1−maxScore)+1 relative to
first data. This requires an exact sponsor tap, while
the marker taps may be a tick late. Try a simpler margin
or a wider table code if this combination is fragile.

## A stronger converse to investigate

Consider a decoder allowed to do *anything* with the earliest
timestamp. Can correlations between the prefix counts rescue
a collision? Use n=m options. Write the time on channel i as
p_i + λ_i C_i with arbitrary origin p_i and rate λ_i. Permit
a fixed sentinel. Compare only inputs where **one** option
moves by one date. Keep all other scalar functions fixed.

1. For i<j, put j−i+1 options at i+1 and all the others
   at j+1 (dates here are relative to D−m). Move one option
   from i+1 to i. The maximum shortage goes from i to i−1,
   with only clock i changing. Thus p_i must precede
   p_j + λ_j(j−i+1).
2. Start with i options at 1, j−i−1 at i+1 and the rest at
   j+1. Move one from j+1 to j. The shortage goes from one
   to zero. Thus p_j + λ_j(j−1) must precede p_i + λ_i i.
   Combine both strict inequalities. With consecutive
   four-tick rate increments and λ_j≤256, can *any* decoder
   handle 23 deadlines?
3. For the latest label, change the second experiment to
   i−1 options at 1 and j−i at i+1. This time the shortage
   stays one and the latest bottleneck changes from j to i.
   Thus the times for a single missing option must decrease
   **strictly** down the whole chain. Sum all the intervening
   margins before combining with the first experiment.

Try the sharp bound when origins lie on a four-clock grid,
then allow **raw** origin shifts via LOW. At three clocks
of separation the permitted jitter windows could just touch
without overlapping. Look for 16 labeled deadlines this
way. A policy TX covers three of every four clocks. Four
offset TX programs on a shared policy wire might suffice
for arbitrary three-clock windows. Include the extra cost
and keep the protocol comparison honest about the different
timestamp and table contracts. Same host allocation.

## Certificates for three profiles

[Serve](../../Pinwheel/Collective/DeadlineServe.lean)
assigns distinct options by removing the selected occurrence.
It permits skipping an arbitrary set of jobs within budget.
The prefix inequalities are necessary. They are sufficient
even if skips come first and the next job takes **any**
currently ready option.

Use raw ticks for b_i and the guard score
4d_i(i−C_i)−b_i. Include score zero, so clipping negative
scores is harmless. Let g be the desired separation in
ticks between different answers. To separate all shortage
levels in order, for 1 ≤ i < j ≤ m it is necessary and
sufficient that

    b_i + g ≤ 4d_i                  (also at i=m)
    4(j−i)i + b_i + g ≤ 4d_j + b_j.

[The proof](../../Pinwheel/Collective/DeadlineScores.lean)
compares i missing at i with i−1 at j. All other differences
of levels reduce to these and the first inequalities.
[An earliest score](../../Pinwheel/Collective/DeadlinePeak.lean)
certifies a minimum drop count. For a positive shortage
the label is unique if, at each fixed shortage, scores
increase with the deadline by at least g.

| Jobs | D | Offset b_i in clocks | Separation | Decodes |
|---:|---:|---|---:|---|
| 15 | 57 | 0 | 4 | shortage and latest bottleneck |
| 16 | 64 | i | 3 | shortage and latest bottleneck |
| 22 | 64 | 4 max(0, floor(i²/4)+1−42−i) | 4 | shortage |

All three [profile certificates](../../Pinwheel/Collective/DeadlineProfiles.lean)
use kernel checks on the triangular inequalities, with
the tie proofs separate. They cover all input lists.
This is a score result. Feasibility of the clock encodings,
RX, commands and physical taps are separate questions.

## Reopen the period limit

D≤64 made duty selection easy. The two eight-bit fields
admit strides as long as 514 clocks, or 128 whole slots.
Near the limit almost every choice of duty fails. Test the
same question on **that** range. Measure origins, widths,
shifts, observer and sponsor words explicitly.

The two shifted pairs above suggest exact lower bounds in
the first-timestamp model. For 1≤i<j≤m and a required
separation g in clocks, expect

    4(j−i)i + 2g ≤ 8D                      to count
    4(j−i)(i−1) + (j−i+1)g ≤ 4D            to label.

This would require D≥62 to count with m=22 and g=4.
Expect D≥57 to label with m=15 and g=4, D≥63 at m=16
with g=3. At D≤128 expect **31** for count alone and
**22** for the latest label with g=3 or 4. Try a single
guaranteed on-time transmitter to remove the uncertain
TX origin. With just the jitter of the return marker,
g=2 might admit a 23rd label. At g=4 try D=121, m=31
for counting and D=122, m=22 for labeling. For 31 use
the same stagger rule with 90 in place of 42.

Investigate the following ways to place each origin.

* Change only the credits and LOW timer. The usable LOW
  range is max(1,4d−258) through min(256,4d−3).
* Add a **single ordinary pulse after the guarded stream**
  with both outputs released. Its duration shifts the idle
  marker while keeping the exact same rank, credit and rate.
  A duration covering one residue system modulo 4d would
  suffice. Include fetch costs and the last guard-to-pulse
  boundary. Check the fastest TX start compatible with duty.

No changes to the entry, no new primitive. Use the same
host budget as above. Compare wall clocks and upload costs,
including any benefit of avoiding a pulse. A bound within
this class will leave nonuniform clocks, nonmonotone rates,
other encodings and multiple replies open.

## An upper limit with arbitrary decoding

[Clocks](../../Pinwheel/Collective/DeadlineClocks.lean)
models the earliest single time among channels p_i+λ_i C_i.
Allow a fixed reference, any origins and any way of reading
this time. Require g ticks between times needing different
answers. For necessity only, take m options for m jobs.
[Shifting a date](../../Pinwheel/Collective/DeadlineShift.lean)
and [moving a tie](../../Pinwheel/Collective/DeadlineTies.lean)
implement all three comparisons above with legal calendars.
The affected clock must actually be first. This resolves
the issue about comparing unrealizable counts.

If rates increase by at least four per rank and never exceed
4D, cancellation gives [both inequalities](../../Pinwheel/Collective/DeadlineLimits.lean)
predicted above. The resulting [bounds and profiles](../../Pinwheel/Collective/DeadlineFrontier.lean)
are sharp in the **affine model**. In the table the period
column gives the smallest maximum period for this particular
job count and separation. For counting use b_i =
4 max(0, floor(i²/4)+1−d_i). For labeling use b_i=(4−g)i.

| Model ceiling | Answer | g | Most jobs | Period needed |
|---:|---|---:|---:|---:|
| 64 | Count | 4 | 22 | 62 |
| 64 | Also latest | 4 | 15 | 57 |
| 64 | Also latest | 3 | 16 | 63 |
| 128 | Count | 4 | 31 | 121 |
| 128 | Also latest | 4 | 22 | 122 |
| 128 | Also latest | 2 | 23 | 127 |

For instance no decoder can count 32 jobs in this range
even with exact time, and 23 latest labels are impossible
at separation three. Two ticks of uncertainty call for
separation three. The g=2 row needs tighter timing. These
are limits on reading a single first marker in this model.
The individual outputs may still contain the full vector.
The argument does not constrain multiple rounds or other
ways of coding dates.

## Any phase with one more word

Let the desired addition to the arrival time of guard i be
Z=Q+b_i raw clocks, with Q≥4D(m+1)+4. Use an
[empty pulse](../../Pinwheel/Collective/CadencePulse.lean)
at PC 1 and HALT at PC 2. Its two duration fields l,r
are stored one less than the cycle counts. With two
overhead clocks the pulse lasts l+r+4, any length from
4 to 514. The proof checks both countdowns, fetches,
pins and the subsequent idle state.

For stride 4d use **encoded** LOW and HIGH both 2d−2.
Divide Z+(2d−2)−4 by 4d. Let h be the quotient, and
q the remainder plus four. This gives h>i. Set the pulse
length to q. In the only overflow, q=515 at d=128,
use LOW 253, HIGH 255 and pulse 514 instead. Thus

    4dh + pulse length = Z + encoded_LOW.

[The field proof](../../Pinwheel/Collective/CadenceTimer.lean)
works through d=128. With 2n−i+h credits the guard
will have at least one left after the payload even when
all options are late. The offset Q is a real cost.
A profile-specific choice can be shorter.

The [marker interface](../../Pinwheel/Collective/CadenceMarker.lean)
now accepts any proved quiet continuation of fixed cost.
[Spectrum.alarmTail](../../Pinwheel/Collective/SpectrumStop.lean)
connects it to a pooled ballot and the previous direct
HALT remains the zero-cost instance. This is an
instruction-level timing statement conditional on the
chosen fields, start and data contract. Actual credit
count, TX widths, release dates and command service
still have to fit.

## A timed table read

[Deadline.consult](../../Pinwheel/Collective/DeadlineBoard.lean)
connects the matching proof to the individual streams, the
first low on the shared wire, the one-bit RX and its result
ledger. Here t is the first nominal data clock and Q uses
raw clocks. With n options, x=t+4Wn+Q, a score s selects
one of the dates

    x + 1 − s,    x + 2 − s,    x + 3 − s.

The first marker already carries the decision address.
There can be ties. The minimum sender lag δ is common to
the scores, and each return tap can read the current or
the previous clock, independently even from tick to tick.
For δ=0 the third date disappears. The theorem uses the
analogous margin condition δ+2≤g.

The [table contract](../../Pinwheel/Collective/DeadlinePolicy.lean)
assigns a value to every such address, including possible
ties at zero. Every count policy fits under Gaps. With
Labeled, every joint policy on the count and latest
positive bottleneck fits as well. At zero use label zero.
Pointwise conjunction implements any family of sponsor
tables. The proof up to here allows arbitrary raw data
lines satisfying that contract. Realizing those lines
by actual senders is a separate constraint.

[chooseMeter](../../Pinwheel/Collective/DeadlineMeter.lean)
also checks a sufficient 16-bit credit bound. Other
hypotheses include the input contract, initial stream
states, adequate lead, stable guard pins, wired taps,
receiver request and delivery of the table. The Tap
model says nothing about analog edges or metastability.

### Separate encoding costs

Compare two sponsor back ends. Use four-tick cells
with three-tick vetoes on every residue class needed.
At g=2, two-tick windows can be consecutive for shortage
one. An isolated rejection between approvals then
cannot fit a three-tick pulse. Try three **short**
streams at stride three, each served from one refill,
for just this part. For the other rows try extending
the two-tick veto outward by one tick away from any
touching neighbor. Compare the resulting lane and
bit costs. Count any RX clock dependencies.

Also test [programmable strobes](collective-strobes.md)
as a way to lift the distinct-rate hypothesis, with
the same decision and a shorter offer code. That
version needs its own clock sources.

## Shortest common origin with one extra word

Can all the slack above be removed? For observer
i write P=4(A+i), h≥i+1, and l for the **encoded**
LOW field. Its range is

    a = max(0,P−259) ≤ l ≤ z = min(255,P−4).

With a compulsory idle pulse lasting 4 through 514
ticks the smallest possible Q is at least

    max_i P_i (i+1) + 4 − z_i − b_i

where the maximum covers the entire expression.
Test exact attainment simultaneously. Choose the
largest h with P h+4≤Q+b_i+z. Take l=z, pulse
length Q+b_i+z−P h. This is at most P+3. A length
of 515 occurs only at P=512, where one can reduce
both l and the pulse by one. Verify with a general
Lean proof and test through the maximum period.
Enforce credit fit separately. Compare with *no*
pulse by scanning Q from the corresponding lower
bound to 2,048 more ticks. A missing solution in
this interval does not rule out later solutions.

Use private offers with dates relative to the
reference deadline A. Try m=15,16,22,23,31 at the
frontier parameters, and an explicit small test with
A=5 and m=4. Use a direct search over matchings for
all tiny merged rows. Check independent integer
predictions, offers, pulses, dates, sample, and response.
Compare the same profiles on the sponsor table cost.
At gap two, assign the consecutive windows on shortage
one to short TX streams of stride three and let the
other windows use stride four. Use a public schedule
per policy owner that can realize any policy without
varying packet times. Seek fewer ports if possible.
Do this within the earlier host allocation. Require
all independent predictions to agree except specific
margin controls, before budgeting pin work.

### Include the upper credit limit

For each observer separately, 2n+1 must fit. Let
H=65535−2n+i. The clock inequality also needs
Q+b_i+a_i ≤ P_i H+514. Test whether these three
conditions are **exact**. Clamp h to H and reduce
l for any requested pulse above 514, so long as
l≥a_i. The intervals for neighboring h overlap or
touch on the integer line since 511+z_i−a_i≥P_i.
An exact result would be about fields and credits.
The TX words and budget for the rest of the system
can impose stricter limits.

### Exact timer result

[Deadline.exact_range](../../Pinwheel/Collective/DeadlineFit.lean)
proves the three predicted inequalities are both
necessary and sufficient. This includes credit
saturation at the top. [Deadline.choose_count](../../Pinwheel/Collective/DeadlineTune.lean)
constructs both duty fields and both pulse fields.
All channels can apply the theorem independently
at the **same** Q. The minimum is therefore the
maximum lower endpoint, provided it is no greater
than any upper endpoint. Tested in
`deadline-proof-17..18`. An attempted import of Fit's
dependency before the first build finished lacked
its object file. It loaded normally after that build.

These are exactly the `Config` constraints for a pulse.
The waveform must still provide the required lead.
A longer LOW can increase that startup time. Aim
for 350 ticks from boot through the first raw test.
The time-saving comparison must also pay for cold
upload. The no-pulse model is assessed separately.

### Planned independent checks

[Host checks](../../test/test_collective_deadlines.py)
compare a recursive enumerator of all matchings
through four options and jobs with greedy assignment
and the prefix calculation. For every stride test
both endpoints and a whole residue system, including
the last credit. Check the six frontier profiles
and fail to instantiate each at D−1. Use all
pairs of sender lags on a tiny board and one-tick
return delays. In a dense example at g=2 allow
both lags to move to one while all returns are
already one late. Predict a silent read of the
neighboring policy.

[Offers and timers](../../scripts/collective/deadlines.py)
supply the [raw model](../../scripts/collective/deadline_raw.py).
For [sponsor programs](../../scripts/collective/deadline_table.py)
seek respectively 1, 4 and 5 TX ports per owner
at gaps 4, 3 and 2. Only the consecutive shortage-one
windows will use a three-clock stream. Verify that
at every possible address the set of policy keys
controlling a low is the singleton containing the
intended key, independently of any chosen table.
These port counts are predictions for one encoding,
with no general minimality assumption.

Try two teams offering 1,3,3,4 followed by all
later dates in order. Swap the last 3 and 4 only
in the second team. This leaves every private
histogram and the shortage unchanged. The latest
bottleneck should move from 2 to 3.

## Host results and costs

`deadline-test-01` passed all six host tests.
`deadline-price-01` records the clock and offer
calculation. Each team has m options and m jobs.
Q is the amount added to the payload end to form
the reference epoch. The table counts TX bits per
team and **separately** per sponsor.

| m | D | Return | Gap | Q with pulse | Q no pulse | Team | Sponsor | Sponsor TX ports |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 9 | Both | 4 | 152 | 148 | 76 | 37 | 1 |
| 15 | 57 | Both | 4 | 3,428 | 3,424 | 1,725 | 856 | 1 |
| 16 | 63 | Both | 3 | 4,024 | 4,020 | 2,032 | 3,416 | 4 |
| 22 | 62 | Count | 4 | 5,224 | 5,220 | 2,750 | 1,305 | 1 |
| 31 | 121 | Count | 4 | 14,757 | — | 7,533 | 3,632 | 1 |
| 22 | 122 | Both | 4 | 10,973 | — | 5,390 | 2,685 | 1 |
| 23 | 127 | Both | 2 | 11,895 | — | 5,865 | 5,503 | 5 |

A dash means no common epoch within 2,048 ticks of
the no-pulse lower bound. At 31 jobs the old sufficient
reserve with a pulse was 15,492. The exact clock
choice saves 735 ticks. Where no pulse works directly
at the lower bound, removing the pulse saves four
ticks and one stored word per meter.

At 23 jobs the sponsor has 277 policy entries.
Three short streams with 15,15,13 cells serve
shortage one. Two four-tick streams of 2,762 and
2,698 cells serve the rest. The position of every
bit is public. A rejection at a tight window is
allowed to cover a spare tick only if that tick
cannot request a different policy. This arrangement
uses an exact sponsor-to-RX path.

### Compare the right tasks

At the same precision of m+1 dates, sending the
calendar to a collector costs m⌈log₂(m+1)⌉ bits per
team and permits an ordinary sort and scan. For
23 jobs that's 115 bits. With a contact per tick
and public columns, [threshold offers](collective-strobes.md)
use m² positions, 529 bits per team. The aggregate
alone then suffices for a decoder to recover all
latest dates. Both approaches need additional work
to turn the answer into a policy decision. The
three-wire protocol here (offers, marker, policy)
instead spends 5,865 TX bits per team and one counter
per rank plus a reference, with no threshold clock
line per rank. The [allocation chain](collective-allocation.md)
also distributes actual assignments. That task uses
different input and output data. Do not compare its
latency as if it only returned the first bottleneck.

### Pin selection

Start with two teams and two sponsors on four jobs,
with and without the pulse. Require identical packet
schedules, two changed TX data bits from the private
swap and the RX bit and CRC as the only reply change.
Check a sponsor change separately. Also try 16 jobs
with three-tick windows and direct HALT. Budget
1.2 million source chip edges. Then try the dense
23-job, five-lane pair with one sponsor and a third,
late control. Predict the label two decision on a
label three input with that single tick of extra
skew. Allow 4.7 million source edges. Finally try
31 jobs with the pulse and a private change of
shortage. Allow 4.5 million source edges. Use the
[existing source and replay limits](collective-arbitration.md#replay-decision).
Stop on any discrepancy. First validate simultaneous
cold boot of two- and three-word programs.

## Connected source

The previous equal-length installation test
[still works](collective-protocols.md#check-of-the-idle-prefix).
The longer upload in the following table uses
three words per counter and two on every
other device. It costs 981 common clocks
including reset. A two-word upload alone
costs 736. Charge idle padding in wall and
device time. Service adds the actual
transactions across the host ports.
There are two teams in each case.

| Jobs | Mechanism | Devices | Wall | Commands | Service | TX bits | Sample ticks after install | RX |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| 4 | direct | 10 | 2,383 | 58 | 14,234 | 226 | 775,772 | 0,1 |
| 4 | pulse | 10 | 2,632 | 63 | 15,459 | 226 | 779,776 | 0,1 |
| 16 | direct | 24 | 17,007 | 241 | 59,408 | 7,480 | 12,307 and 12,304 | 0,1 |
| 23 | pulse | 32 | 47,019 | 460 | 113,528 | 17,233 | 35,287 and 35,285 | 0,1 |
| 31 | pulse | 36 | 58,145 | 507 | 125,100 | 18,698 | 31,201 and 30,717 | 1,0 |

The four-job sponsor change alone flips the
second answer to zero at 772. The 23-job
case with one extra clock to a team samples
at **35,286**. It reads zero in place of one
at label three. Keep this negative control.
At 31 jobs the actual key goes from (30,0)
to (31,0). No label selection in that pair.

`deadline-source-01` at `17cbe667` used
940,466 chip edges. `deadline-source-02`
at the same revision used 4,513,824,
`deadline-source-03` at `11fba644` used
4,186,440. The latter two had unrelated
standing order work in progress. All three
use the same runner and deadline programs.
Retain the attempt folders, including their
status records and response packets.

### Replay decision

Use a clean commit, same two digital models
and same [comparison conditions](collective-arbitration.md#replay-decision).
Run `deadlines_small deadlines_direct
deadlines_dense deadlines_count`. Budget
9.7 million edges per cut and per simultaneous
source regeneration. Require 12 sessions and
9,640,730 edges, the full comparisons with
the three pilots and trace
`dd15964c16b94fd37102063ff9dd239a6bfb7c842994fb712b231a273d0dd93e`.
This checks the aligned mixed cold uploads as
well as the old direct ones. No claim about
board timing or load.

### First reply and look-up verified together

At clean `6679f93b` the joined replay
`deadline-pins-01` finished in 2,791.634 s.
All 12 sessions, 9,640,730 edges per digital
model and the expected source trace matched.
Per-suite files are byte-identical between
RTL and the functional guard-03 gates.
Common result digest
`617bda68fd566bbba2ce22d29c92c4c5a6088c21e8d8d1677fc8da1259ed8723`.
Compared each case to the corresponding
source pilot outside source flag and partition
metadata. The wrong answer at 35,286 is
reproducible too. Real skew remains unmeasured.

The initial command with `deadline-01` stopped
at the freshness check. Keep that earlier Lean
build log untouched. Preserve the fresh
`build/collective/deadline-pins-01/passed.json`,
suite files and pilot records. Reproduction
needs the [local digital inputs](collective-arbitration.md#replay-decision).
