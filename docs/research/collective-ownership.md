# When does splitting ownership change the best program?

Take the [triangle experiment](collective-triangles.md) at
`579d292d`. Suppose an extra, independent participant must authorize
each A edge. Each has four bits. Everyone can still execute the literal
eight-position protocol. The extra party just sends the stream for
its own A. Can seven still work? The fastest program may depend on who
has the data, even with the computation and the hardware unchanged.

## Scope and test

Consider a finite loop-free multigraph of variables, with a separate
owner for each edge. An edge is a private binary relation between the
values at its endpoints. Parallel edges impose independent tests. Each
variable has n ≥ 2 possible values. Count the assignments that satisfy
every edge, modulo two. Every stream is a fixed arbitrary function of
its local relation. Take the parity of the excess time of one
[intersection count](collective-intersection.md). Keep the decoder
fixed in this study. The stronger triangle theorems do not automatically
extend to other graphs.

Try to classify **exactly when** the literal n to the power of the
number of variables can be improved. The competing hypotheses are
that a triangle anywhere suffices or that even one additional owner
can prevent every improvement. Try to find a lower-bound certificate
by grouping the owners into two teams, each of which touches every
variable. Test a construction on odd cycles using
[Christandl and Zuiddam, Theorem 3.1](https://arxiv.org/pdf/1606.04085#page=11).
For the edge coloring see [Penev, Chapter 12](https://iuuk.mff.cuni.cz/~ipenev/KGLectureNotes.pdf#page=210).
Separate known mathematics from its application to this device.

Develop a compiler from local relations to actual TX bits or a
certificate of optimality of the direct code. Check repeated roles,
orientation, even and odd cycles, cut vertices, disjoint components,
leaves and a duplicated leg. Verify the general lower-bound argument
in Lean and use independent evaluation on finite instances. Test
whether the reduction in positions also saves elapsed clocks. Account
for local precomputation and the cost of a host allowed simply to
gather all the relations.

Use the [same local allocation](collective-protocols.md#initial-allocation),
guard-03 sources, fixed clock and [pin runner](collective-protocols.md#replay).
Budget at most 200,000 more RTL chip edges and a short gate sample
after the current simulation. Stop on unexplained disagreement or
resource pressure. No new layout or changes to the candidate.

## Let the host choose the duration decoder too

Challenge the fixed decoder at the smallest obstruction before
generalizing. Duplicate the owner of A in the two-by-two triangle,
so an edge counts only if both approve. Allow any common function of
duration. Try to prove a lower bound for two *different* invertible
A inputs with singular difference. Can the same two B and C encoders
give both bilinear pairings on five positions by changing the active
mask? If five positions are impossible, each near-unanimous A (all
but one edge approved) will need six. In a seven-position code that
leaves at most a single deletion. Test the implications of that
deletion on invertible B and C, including the possibility of a
nonlinear decoder. Keep the [single-listener result](collective-triangles.md)
separate. Stay within the allocation above.

## Result

For a nonempty graph without isolated vertices, **the literal program
can be shortened exactly when there is a leaf or an entire connected
component is an odd cycle**. In particular, a triangle with an extra
owner of one leg takes all eight positions for two labels. Attaching
a leaf to the triangle lets us remove the leaf, but also rules out
the seven-position code on what remains. Who sees which inputs
changes the computation available on the wire.

This classification is for independent owners and a fixed final
parity test. There is a stronger result for the smallest example.
Even if the host may choose *any* function of the elapsed time,
independent approval changes the minimum from **seven to eight**.
No linearity, balance or common codebook is assumed of the senders.

### Compiling a join

[Interaction](../../Pinwheel/Collective/Interaction.lean) represents
one position by one test per owner. Each depends only on that owner's
input. A list of positions has a length k and a number h of unanimous
positions. Under the [launch contract](collective-intersection.md),
BUSY falls at 337 + 5k + h. One program returns the low bit of h.

| Construction | Local action | Result | k | h |
| --- | --- | --- | --- | --- |
| Concatenate | Append bits | XOR | Sum | Sum |
| Distribute | Send all pairs of bits, AND within each pair | AND | Product | Product |
| Substitute | Change each owner's input locally | Evaluate on the changed tables | Same | As on those tables |

The Lean proofs include the event time, the exact 1–65,535 length
test and the identity between the local streams and the program's
columns. Concatenation pays the 337 clocks once. A product can
overflow a transfer even when both factors fit. The active count
can reveal information beyond the requested bit.

Write v for the number of variables, s for the number of degree
at least two, c for the number of components that are odd cycles.
Then the optimum K satisfies

\[
                 n^{s-c} \le K \le n^s \le n^v.
\]

To see the lower bound, split the owners into two teams. If d variables
touch both teams, have each team choose a word of d labels. Fill all
other variables with zeros. Put a single one in each relation at the
entry specified by its team's assignment. The join has a unique solution
when the words agree, none otherwise. That gives an identity matrix
of side \(n^d\) on these inputs. Each simultaneous position is an outer
product across the teams, so at least that many positions are needed.
[InteractionShared.lower](../../Pinwheel/Collective/InteractionShared.lean)
proves the implication for any such split, including disconnected
graphs and private variables. Arbitrary Boolean local tests still
give outer products.

The maximum d is s−c. In each connected component, join a dummy
vertex to all odd-degree vertices and alternate colors along an
Euler circuit starting at the dummy. Every vertex of degree at least
two has both colors, even after the dummy edges are removed. In an
all-even component, start at a vertex of degree at least four if
possible. It has an internal visit even if the two end colors agree.
If there is no such vertex the component is a cycle. An even cycle
works. On an odd cycle exactly one failure is necessary and sufficient.
This uses the usual [Euler coloring argument](https://iuuk.mff.cuni.cz/~ipenev/KGLectureNotes.pdf#page=210).

For the upper bound, enumerate assignments of the s shared variables.
A degree-one variable appears in just one private table. Sum over
its labels locally by XOR, including both endpoints for an isolated
edge. The distributive law gives exactly the parity of all solutions.
When c = 0 this meets the lower bound. When c is positive we can do
strictly better than \(n^s\).

### Replacing an odd cycle

Read the cycle in order, transposing tables for reversed edges. The
answer is the trace of the ordered matrix product over GF(2). With
two labels and odd length L, apply [Christandl and Zuiddam's cycle
construction, Theorem 3.1](https://arxiv.org/pdf/1606.04085#page=11).
Here is the implementation using the [seven positions](collective-triangles.md)
and explicit binary arithmetic.

Start from the trace on one table. Replace the first table by XYZ.
When its local coefficient is a rank-one matrix \(u v^T\), expand
\(u^T X Y Z v\) in four positions. When the coefficient M is
invertible, use seven positions for \(\mathrm{tr}((M^T X) Y Z)\).
Exactly one first coefficient stays invertible. The length therefore
changes by \(k \mapsto 4(k-1)+7\). From length one this gives
\(2^L-1\). [OddCycle](../../Pinwheel/Collective/OddCycle.lean)
proves the construction by induction, its value, the fit cutoff
L ≤ 15 and the elapsed-time result conditional on launch.

For larger n, take tensor powers on simultaneous blocks of side
\(b=2^a\). Each index is a word of a bits. The requirement that
two adjacent indices coincide factors over bit positions, so the
coefficient of each tuple of table entries is the product of those
binary coefficients. Use the largest aligned blocks first. At
each smaller b, let q = floor(n/b). If q is odd, cover the
\(q^L-(q-1)^L\) new blocks at cost \((2^L-1)^a\) each.
If q is even those blocks were already covered. The b = 1 step
handles the unmatched labels directly. Since n ≥ 2, at least one
block saves positions. Multiply the component programs as above.

The tour argument, summing out leaves, tiling and correspondence
to Python are mathematical arguments and tests. The Lean theorems
cover the indicated individual steps. The classification decides
when a saving exists. It does **not** give the exact minimum on
arbitrary odd cycles.

### Why seven fails even with a nonlinear clock decoder

[Approval.optimum](../../Pinwheel/Collective/Approval.lean) uses
two-by-two matrices and no restriction on the common duration decoder.
Suppose seven positions work. Full approval must enable all seven
by the [six-position impossibility](collective-triangles.md).
For any other approval at least one position must go dark, since
some query distinguishes the two approvals.

The key [two-mask lemma](../../Pinwheel/Collective/ApprovalPair.lean)
concerns two possible invertible A inputs a and a′ with nonzero
singular difference D. Keep the same B and C encodings and decode
their simultaneous hits through masks m and m′ respectively.
The masks together require at least six positions. Here is why.

1. Each mask has at least four positions, since an invertible a
   distinguishes all sixteen B's and all sixteen C's. If their
   union has at most five, one mask has size four or they coincide.
   Equal masks cannot distinguish the two pairings.
2. On the four positions of m each projected encoding fills the
   cube. The zero and singleton probes force the decoder at counts
   zero and one to be false and true. Each B projecting to a
   singleton reads one bit of C's code. These four rows separate C.
3. There must be two singleton rows with different nonzero changes
   DB. Otherwise choose C annihilating the sole possible change
   under the trace pairing with CD nonzero. Then CD times the
   inverse of a is nonzero and invisible to all four original
   rows. [ApprovalChange](../../Pinwheel/Collective/ApprovalChange.lean)
   formalizes this step.
4. Each changed row needs the same extra position. If it loses
   its old singleton, it reads just that new bit. If it keeps it,
   it must read old XOR new. The only alternative, OR, would contain
   the old nonzero linear form and hence equal it by balance.
   Two losses give identical new rows, two retentions give identical
   changes. A loss at B and a retention at B′ force a′B = DB′,
   hence DB = 0 since \(D (a')^{-1} D=0\) for this pair.
   All three cases contradict the choice of rows.

Number matrix entries from the low bit in row order. Approving mask
7 permits a = 6 and 7. Approving mask 11 permits 9 and 11. The
lemma forces both approvals to delete exactly one position each.
Set A to 15 and let I be identity and S the exchange matrix.
Approval 7 changes the answer at (B,C) = (I,I). Approval 11 changes
the answer at (I,S) and (S,I). Each changed answer forces the
deleted position to have been active. Since a position factors
over the owners, the latter position is also active at (I,I).
Both deletions give the same count there and require **opposite**
answers. This proves the contradiction. Padding and the literal
code give the result at every length. This argument uses a common
count decoder. Observing the complete bitmap is a different problem.

### Evidence and cost

[The compiler](../../scripts/collective/ownership.py) returns
`plan(n, edges)` with `lower`, `positions`, `cut` and `fits`.
Inspect `encoder(i).circuit()` for the XOR program, or give
`encoder(i).encode(bits)` the row-major private bitmap. The cut can
be checked by counting vertices touched by both teams. Each owner
can compile without access to any other table.

```sh
lake --no-cache build Pinwheel.Collective.InteractionShared Pinwheel.Collective.OddCycle Pinwheel.Collective.Approval
python3.12 -B -m unittest test.test_collective_ownership
```

The test checks every nonempty simple graph on five available labels
(1,023 edge sets) and every nonempty graph with multiplicities 0–2 on
four labels (728 edge multisets), omitting unused vertices. It compares
the cut against brute force, checks the multilinear identity on all
basis inputs for L = 3, 5 and 7 and recovers the emitted linear forms
symbolically. Local pilots `ownership-pilot-01` through `03` compare
XOR schedules. Sharing quadrant sums reduces 871 additions for
distinct masks to 266 in the five-cycle below.

The [source replay](../../scripts/collective/ownership_pins.py)
at `8630cea9`, `ownership-source-01`, covers 158,768 chip edges.
`approve` handles the extra edge correctly. Simply reusing A's
seven-bit encoder for both owners makes all four chips report odd
on 1111,1111,1111,1110 with six valid assignments. That silent failure
is retained as `approve-wrong`.

In the five-cycle with four labels and mixed edge directions,
changing the last table's last bit changes the literal
count from 64 to 73. Both runs use the same 195 commands across five
ports, including installation and two launches.

| Program | Active counts | BUSY fall | Clocks per warm launch | Cold through both launches |
| --- | --- | --- | ---: | ---: |
| 1,024 literal positions | 64, 73 | 5,521, 5,530 | 6,727 | 14,190 |
| 961 compiled positions | 50, 45 | 5,192, 5,187 | 6,349 | 13,434 |

The saving of 378 clocks per launch assumes precomputed TX data
and separate hosts. The answer is the low bit. The activity count
itself may move in the opposite direction. Only 80 raw bits would
have to be gathered centrally. This example isolates the effect of
changing the wire computation. See the
[intersection experiment](collective-intersection.md) for a regime
where the number of independent owners makes gathering expensive.
