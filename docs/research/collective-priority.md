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
