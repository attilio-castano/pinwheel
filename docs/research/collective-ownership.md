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
