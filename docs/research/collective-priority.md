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
