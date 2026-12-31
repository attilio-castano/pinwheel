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
