# What information survives a priority pass?

Part of the [language study](collective-language.md#what-must-be-communicated-to-decide-just-the-last-job).
Compare at the register boundary. Only the jobs
that are still ready may request the next service.
One priority pass tries each job once in order.
A winner silences its later conflicts. Each job
knows its own row. No controller sees the graph.

## Can we erase a whole pass?

Suppose several committees each have their own
conflict rules. Each acts in turn on the survivors.
Try replacing the entire sequence by one pass over
the union. This might resurrect a job. An early
winner i can reject j, then lose to k. A single
pass knows about k first.

**Conjecture at `83f5f66d`.** Write t(j,i) for
the first pass where j conflicts with i. Ignore
missing edges in comparisons. One pass suffices
for every input iff

    k < i < j,   t(j,i) < t(i,k)    implies    (j,k) is present.

If a rejection lacks a final witness, follow the
job responsible. Seek a failure with just three
requests even in a history with many passes.
If the conjecture holds, use it to schedule existing
[repair jobs](collective-language.md#test-a-repair-policy).
Allow subsequent use of the whole register and
observation of a grant in the final pass. Do not
claim the same transcript, charges or elapsed time.
Account for the cost of deciding whether to fuse
when the policies are private.

## When is a range a complete specification?

At each job let the earlier **outputs** determine
whether there is a choice between zero and one.
With a choice copy the local request. With none
take the only possible decision. Test whether
these machines are determined by their reachable
sets alone. Look at composition, particularly
commuting machines, and also two different orders
of applying priority rules. Compare the sets
that one more row can distinguish with a join
semilattice. Test what becomes of the conjecture
when a standing request is forced between passes.

Use the same [comparison contract](collective-language.md#comparison-contract).
Prove general results in Lean. Test the predictions
against a small exhaustive enumeration, a plain
queue oracle and raw pin runs where useful.
Retain failed identities as tests. No further
connected comparisons assumed here.

## The test is exact, including the size of a counterexample

[**Sweep.exists_pass**](../../Pinwheel/Collective/FlowSweep.lean)
proves that *any* single replacement priority pass
on these jobs exists for all requests exactly under
the shortcut condition above. The statement includes
zero passes. The empty graph is then the identity
on the jobs. The Lean condition uses an equivalent
prefix test. At a pass mentioning (j,i), (i,k)
has not appeared even in that pass, but appears
somewhere. This is possible exactly for a strictly
earlier first appearance of (j,i).

* **Pairs force the program.** Request i and j
  alone. The earlier i survives. Job j survives
  exactly when no pass mentioned that edge. So
  every effective row of any single replacement
  has to be the union.
* **Triples force the order.** Request k, i and
  j. With the two edges in the stated order,
  i is still present at the first conflict with
  j. This kills j. If (j,k) is missing the single
  pass keeps j, since k blocks i. This is a
  complete test. Only the largest job's bit
  on each ordered triple is needed when testing
  against the union.
* **Why three suffice.** Induct on the index of
  a rejected request j. At the moment of rejection
  some earlier i won. If it survives we are done.
  Otherwise induction gives a final winner k in
  conflict with i. That conflict must have first
  occurred strictly after i beat j, since k was
  present throughout. The shortcut gives a final
  witness against j. No two survivors conflict.
  Thus the survivors satisfy precisely the
  recursive specification of greedy admission.

`flow-proof-217` checks the witness, criterion,
completeness, uniqueness and existence theorems
in Lean with the standard axioms.

## Can we test a sequence of individual votes?

Try arbitrary lists of early votes with both
renewals. Direct input and output on the jobs,
no workspace or expiry. A slot with speaker set
S and listener set L makes a rectangular cut.
Singleton requests should forbid self contact.
Pair requests should determine which edges are
present and their direction at **first** contact.
Latter contacts in either direction would be
irrelevant. See if the same triple test then
characterizes the entire sequence. Try a compiler
which treats earlier conflicts as permission to
use either direction later.

Ignoring direction and time gives a familiar
[biclique cover and subcube representation](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v21i1p19).
The [binary coloring bound](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v16i1n34)
is a useful first check. Priority arbitration
using successive dominant bits is also standard,
as in [CAN](https://www.analog.com/en/resources/app-notes/an-1123.html).
Here test which graphs of *many* surviving winners
can use these ideas and where a static cover fails.
Compare a path, groups of tied jobs, disconnected
components and an exclusive choice between whole
programs. Stay within the same comparison limits.

## A complete test for a list of cuts

[Cut.check and Cut.compiled](../../Pinwheel/Collective/FlowCutVote.lean)
give two equivalent ways of verifying **every**
program of the stated form against a priority
graph. Each slot is an A vote, with both markers.
Its S and L can overlap in the proposed program.
Require the right final ready/early register for
every direct input with any compatible phases.
There are n sites. No temporary sites, changes of
renewal, phase tricks or B votes.

One test uses requests. Try each job alone,
then every pair. For each triple try all three
together and inspect only the *last* job.
That suffices. In total this asks for

    n + 2·choose(n,2) + choose(n,3)

output bits, in place of all n·2ⁿ. The
[static test](../../Pinwheel/Collective/FlowCutOrder.lean)
is often simpler.

1. S and L are disjoint in every vote. A
   singleton could otherwise disappear.
2. Each conflict appears at least once from
   earlier speaker to later listener. Every
   such appearance is a conflict.
3. A later speaker may point to an earlier
   listener **only after** the opposite
   direction has already occurred.
4. Apply the shortcut test to the first
   appearances. This accounts for speakers
   who might later disappear.

[Why reverse contacts are harmless](../../Pinwheel/Collective/FlowCut.lean).
Two survivors of any prefix have never faced
each other in it. If the lower job survives
every pair test, the proposed reverse contact
requires the forward one in the strict prefix.
Otherwise the later job is still there in the
pair test, and the lower one loses. Consequently
every active contact is forward. In a single
cut, every speaker is outside the listeners.
It gives exactly the same result as a greedy
pass over the edges of that cut. The earlier
proof now applies verbatim.

In a [repair](collective-language.md#test-a-repair-policy)
on these jobs, route this program into the n
sites after recording. Its t cuts take t slots.
The same grants can immediately feed the next
program. A separate final probe of any one job
gives n+1+t+1 slots overall. The original n-vote
pass can sample a grant in place. Charge the
extra probe when comparing them.

`flow-proof-218..220` check these results,
including the conditional device theorem under
`Readout`, with standard axioms. The test says
nothing about whether the old public answers
or charges match. Recompute all budgets and TX
tapes after a rewrite. Do not apply this rule
across a release or a measurement used by the
caller.

## Two constructors and three different prices

Try a nonempty block of jobs. Keep every request
in the block. Build larger policies on disjoint sites.

* **Both** runs P and Q independently and keeps
  both results.
* **Prefer** runs P if it has any requests, and
  otherwise Q. Drop all requests on the losing side.

These are special cases of the priority rule. Put
P before Q. Between them include no edges for
both, all edges for prefer. Preserve order inside
each. In graph terms this uses disjoint union and
join. The program structure also gives a way to
price a decision without revealing actual demands.

**Comparison at `2bb15198`, before tests.**
One private request bit and one required local
grant per job. No other input at a job, with
the whole policy and local role known. Every
job may decode with unlimited local computation.
Count the entire common transcript. No private
observations about other jobs. First permit any
deterministic public transcript. Separately allow
one simultaneous batch of Boolean ORs of arbitrary
per-job functions of the request. Even an absent
job can send. Compare to the direct early-vote
program in the interaction language. Test

| Rule | Maximal teams M | One batch C | Interactive A slots T |
| --- | ---: | ---: | ---: |
| Block | 1 | 0 | 0 |
| Both | M₁ M₂ | C₁ + C₂ | T₁ + T₂ |
| Prefer | M₁ + M₂ | 1 + C₁ + C₂ | 1 + max(T₁,T₂) |

Expect at least M different interactive transcripts.
For each maximal conflict-free team, ask for it
and all the jobs it would reject. Any two teams
have a cross conflict. The later endpoint requests
in both cases but must give itself different grants.
This should prove optimality for balanced choices
and arbitrary products of optimal powers of two.
When the counts leave a gap, test whether the
schedule can be shortened.

For the batch bound try a stronger induction.
Some input must turn on C positions, **with a
nonempty input**. If the batch must also tell
a public observer whether there is any request,
expect C+1 positions on, possibly on empty input.
Fix the first side empty to test the second.
Lock the positions actually fired by the second
side. Consider the first side on the others.
Under prefer, a winning job on the second side
now requires knowing whether the first was empty.

Try making one vote decide between two entire
programs by sharing all their remaining dates.
When both subprograms need to run, test whether
we can give either back its own dates. Track
the abstract reply bits, local orders, control
waves, charges, sites, delivery time, reserves,
RX and actual host traffic separately. Count
the installation of any decision table. Keep
earlier failed delays. Use the same small-run
limits, then decide separately on pin evidence.

### A batch costs exactly the number of preferences

[Choice.Exact.pair](../../Pinwheel/Collective/FlowChoiceBatch.lean)
attains C. In one simultaneous batch, ask
whether there is any demand under each preferred
left child. A job can determine its own grant
by combining its private bit with the answers
where it lies on the right. Any nonempty subtree
has a winner. No query is needed at a block or a
both node. Add one query over all jobs if a public
observer also wants the presence of any demand.

[The lower bound](../../Pinwheel/Collective/FlowChoiceCost.lean)
allows arbitrary per-job Boolean offers in each
position. The [local information condition](../../Pinwheel/Collective/FlowChoice.lean)
only says that equal words and the same private
bit at a job give that job the same result.
There is no independent decoder of the whole
assignment. Here is the induction for C.

1. Without the extra question some **nonempty**
   input lights at least C positions. With that
   question some input lights at least C+1.
   At a block the two inputs empty and full
   must differ on at least one position if the
   extra question is asked.
2. Consider the positions offered by Q alone.
   They suffice for Q since P could be empty.
   An observer can supply P's contributions on
   that known input, even if P sends on absence.
   Pick an input y to Q with the guaranteed
   number of positions lit. They stay lit
   whatever P does.
3. P's contributions on the remaining positions
   suffice for P. Under prefer they also determine
   presence at P. If Q has requests, use a job
   that wins there. With y fixed, its grant
   tells us whether P is empty. If Q has none,
   the extra question was asked, so it tells
   us the same thing.
4. Apply the induction to those remaining
   positions. The charges add, including the
   extra one exactly at prefer. Without an
   extra question, y already ensures nonemptiness.

The result even bounds how many **simultaneous
high OR answers** some input requires. This does
not count private senders or predict power.
`flow-proof-221..223` check the rules, argument
and matching construction with standard axioms.

### Feedback attains the transcript bound on balanced policies

[Choice.Witness](../../Pinwheel/Collective/FlowChoiceCount.lean)
constructs a family of nonempty inputs that require
distinct public transcripts. For both, combine every
pair of witnesses. For prefer, take either a first
witness with **every** second job requesting, or a
second witness with no first requests. Across the two
cases some job that wins in the second case requests
in both. This is the key to the bound with **local**
outputs. No assumption about OR or number of rounds
is needed. With b fixed binary observations the
witness size is at most 2ᵇ. A data-dependent stop
needs to be counted in the transcript.

[Choice.parallel](../../Pinwheel/Collective/FlowChoiceVote.lean)
overlays two lists of early votes by taking the union
of their speakers and of their listeners on disjoint
sites. Pad a short list with silence. This works when
one side has no live jobs, or one program is empty.
Under prefer a single vote by P against Q establishes
exactly that precondition. Under both, run one list
at a time. Renew both holds throughout. No branch or
patching by a host. Charge each site for its own
resulting contacts even while silent.

[Choice.Plan](../../Pinwheel/Collective/FlowChoiceCode.lean)
compiles all three results together. `leaf`, `.both`
and `.prefer` carry the one-batch list and optimality
proof, the transcript witnesses, and the actual
feedback votes and their cost. The
[transcript proof](../../Pinwheel/Collective/FlowChoiceTranscript.lean)
uses just the A component of the executed word in each
slot. These t bits and the job's own request suffice
to determine that grant. Every composition of products
and equal-height preferences starting from blocks
satisfies M = 2ᵗ. In this case no deterministic
public communication method in the stated model
can use fewer bits. `flow-proof-224..228`, standard
axioms. This optimality is about the decisions
inside an existing register. Loading, control wires,
credit drain and reading the register are additional.

For example, eight alternative banks, four independent
lanes in each, four ordered requesters per lane, gives
128 jobs, 2,048 maximal teams, C = 103 and T = 11.
The first nonempty bank gets the whole resource.
Each of its four lanes can now select its first
requester. No other lane participates. Try this as
a source of the voters in a calendar search.

The proposed next instruction
[looks for the first silence](collective-silence.md).
Only the jobs still ready here get to object.

## When a set of outcomes is the program

[Selection.Greedy](../../Pinwheel/Collective/FlowPrefixRule.lean)
uses one local law. At j compare the outputs so
far with a possible output. If the prefixes match
and the request at j agrees with the possible next
bit, take that bit. This describes a walk down
the tree of all possible results. Follow the
request whenever that branch exists.

This law implies causality. It also implies that
every output is a fixed point. Even replacing
**some** earlier inputs by their eventual outputs
leaves the result unchanged. Two such functions
are equal iff their ranges are equal. Every
nonempty finite set of results of fixed width
gives a rule by the tree walk. There need not
be a cheap implementation.

[Selection.exact](../../Pinwheel/Collective/FlowBranches.lean)
says exactly when two such rules in sequence still
obey the law. Let F feed G. At any prefix of
G(F(x)) where *both* next bits are possible in
the final range, both must be possible after
the prefix of F(x), **for every x reaching that
point**. A single lost choice disqualifies the
composition. Changing just that bit of x would
retain the prefix but fail to make the required
choice. Conversely, at every genuine branch F can
preserve the input and G can pass it through.
At all other prefixes the answer is forced.

When the two rules commute, the condition always
holds. Their composition is the rule for the
**intersection**. At the critical bit try
replacing earlier inputs by F's outputs. F would
give the same result. Applying G first instead
now reaches the final prefix. G and then F must
both honor any possible choice there. Commutation
transfers this answer back to the original order.
The price for commutation is a condition on
functions. Idempotence and knowledge of both
ranges alone cannot justify this optimization.
Local `flow-proof-255..256`, standard axioms.

### Try reconstructing the jobs

For a queue with standing vetoes, infer a conflict
on every pair never granted together. Force every
job unless there is a reachable rejection without
an earlier inferred blocker. Test whether these
maximal rows give a canonical single pass whenever
one exists. Then try shrinking rows by covering
the reachable blocked cases, and counting the
genuinely different ways of adding a job. Include
the unrestricted final reporter test above.
Keep the same comparison limits.

### One plan, two programs, one cheap verifier

[Rule](../../scripts/collective/flow_choice.py)
takes block sizes, `both` and `prefer`.
`batch` emits the C simultaneous questions with
their destinations. `program()` emits T early votes
with real feedback. Use
[`infer(p, expected)`](../../scripts/collective/flow_cut.py)
for the graph test. Leave out `expected` to recover
the only possible graph. A failure returns a request
and affected job. In particular `fuse` drops all
grant samples and returns either an unsampled pass
or a witness against the union.

The first test `language-choice-01` caught an
interface error. Priority samples all winners by
default. Calling `unmetered` explicitly before
fusion keeps counts out of this claim. Attempt 02
checks every expression through five jobs, including
different block sizes, against all requests, the
graph oracle, the simultaneous plan and the Flow
report. It also checks both bank prices.

Attempt 03 checks all labeled rectangles at two
sizes, including self contacts. Run
[`exhaustive(n,t)`](../../test/test_collective_flow_choice.py)
to compare the inferred graph against *every*
possible priority function by its entire truth
table. Also test each rejection against the empty
graph with the returned witness for that target,
and each triple against the unique pair candidate.

| n,t | Programs | Valid | Self | Reverse | Missing shortcut |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3,3 | 262,144 | 8,706 | 214,193 | 39,139 | 106 |
| 4,2 | 65,536 | 2,380 | 53,200 | 9,923 | 33 |

All verdicts agree. About 12.1 CPU seconds total.
These are register checks. Different pulse patterns
or retention costs remain visible to a physical
observer. At 256 jobs we can now check all requests
of the 15-slot schedule statically against its graph.
