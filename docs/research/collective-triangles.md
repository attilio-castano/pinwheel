# Does a better decoder save a wire position?

The [intersection experiment](collective-intersection.md) turns
elapsed time into a sum of products of local bits. The graph test at
`e85d0450` needs seven positions for parity and eight for the exact
answer on two vertices per part. These minima hold even with arbitrary
local encoders and a common arbitrary decoder of elapsed time.

## Stronger test

Allow the listener to see the **whole bitmap** on the wire, keep
its private matrix and choose a different Boolean decoder for every
possible private input. Ask that all three owners can answer. Do six
positions suffice for parity now? Keep each input stream a fixed
function of that owner's graph, with no dependence on replies. This
still allows the refills themselves to depend on actual edges.
Check both the lower bound and its scope. A result which allows
arbitrary pulse decoding would also apply to a plain simultaneous
wire protocol with one AND observation per position, even if it
does not implement the duration code at all.

Also consider the single-listener case. If only the first party
needs an answer and can inspect the whole response, how much
information about the product of the other two matrices must it
learn? Try to pin down the difference between a common public
answer and the minimum sufficient statistic at just one owner.

Use the current local allocation. Start with algebra, small
counterexamples and Lean. Keep the original candidate and pin
budgets fixed. Distinguish sharp theorems, exploratory searches
and evidence on the emitted programs.

## A single listener

Suppose the owner of A can use A and the **entire bitmap**. Even if
it also masks this bitmap with its private stream, two input pairs
giving the same public product of the B and C streams would have to
give identical answers for all A. A with a single one reads any
chosen entry of BC. Thus the intersection of the other two streams
must determine BC itself, over the two-element field. A listener can
ask for the parity of a **new** graph after both transmitters leave.

Here is a finite obstruction. Let F and G be the families of masks
assigned to the six invertible matrices on each side. Try six positions
and pad shorter codes with zeros.

1. Multiplication by a fixed invertible must distinguish all 16
   matrices, so its mask needs at least four positions. There are 22
   masks of weights four, five or six. Each side needs six distinct
   ones. At each fixed mask in F all six members of G must remain
   distinct after intersection. The same holds in reverse.
2. Reserve all 36 pairwise intersections F × G for invertible
   products. Some may coincide. A nonzero singular input on the
   left must give a mask whose projections onto G avoid *every*
   reserved value. Moreover, across the six projections **no single
   observation may occur three times**. Multiplication of a nonzero
   singular matrix by the six invertibles gives three results, each
   occurring twice. The same restrictions hold with the sides
   exchanged.
3. At each fixed mask of G, at least nine different observations must
   remain among **all** candidate nonzero singular masks on the left.
   There are nine such inputs and right multiplication is injective.
   Use a separate candidate set at each projection if desired. Even
   with this relaxation no family works on both sides.

The [Python check](../../scripts/collective/product_bound.py) takes
`python3.12 -B scripts/collective/product_bound.py` for the complete
test. It checked all 74,613 choices of F. There were 313,368 ordered
pairs surviving step 1. Only 180 left room for nine on the first
side. None passed both sides. The best minimum over all required
projections was eight. This result uses no quotient by permutations,
matrix labels for the masks or assumption of linearity. The flag
`--reduce` gives a separate quick run by permuting positions and
allowing exchange of the two sides, justified by transposition.

### Next check

Verify the argument independently in Lean. Try choosing a mask
which is earliest among all possible completions of a fixed partial
family. A swap of two positions preserving that family cannot move
the new mask earlier. This should reduce the kernel cost without
requiring a list of trusted representatives. Keep expensive
evaluations in the separate witness package. Use a short timing
pilot first. Record an incomplete proof if this is too expensive.
