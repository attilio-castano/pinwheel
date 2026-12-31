# One wire and the missing prime

Start with the [single-line test](collective-histogram.md#two-comparisons-without-a-phase-register).
Does the arithmetic of the *length of one cell* determine
how much a network can learn about its input?

Give each member either role A or role B and one private
bit per item. A role is present if at least one of its
members is active. Complement the bits to count
unavailability. A host expands its bits locally. Each
calendar position has W four-clock TX symbols, ending
in a guaranteed blank. For each preceding symbol choose
a fixed mask A, B, U (either) or blank. A true mask sinks
a common line for three clocks, then releases it for one.
Wait repeatedly on low level with guards of strides four
and eight, eligible at the first symbol. No crossed feedback,
extra register, local count or previous-position dependence.
A protocol in this class is successful when the two bills
and public g alone determine all four bins.

## Conjecture before running

For n ≥ 3 predict the following exact laws. Let d be
the smallest integer ≥ 2 coprime to n, equivalently
the least prime that does not divide n.

| Full width W | Success possible exactly for |
| --- | --- |
| 2n | g < n(n−1) |
| 2n+1 | g < n²−d |

The longer case can gain a whole row of the triangle,
with an arithmetic penalty. Test against all represented
guard costs, including choices not found by any search.
The prediction at n=32 is a first alias at 1,021.
This should fit **1,008** full positions in 65,520 TX
symbols with both credits below 65,536. For widths ≥66
the TX bound alone limits the input to 992. For smaller
widths test a converse, including both parities.

### Proposed programs

Let C,E count the stride-four and stride-eight matches.
In each run of l active symbols expect l and ceil(l/2).
Put X = C−E and Y = E. X counts disjoint adjacent
pairs and Y counts the maximum number of nonadjacent
active symbols. Thus 0 ≤ X ≤ Y ≤ n. Use the older
bin order both, B, A, neither with **presence** as yes.

* W=2n. Number the 2n−1 data symbols from zero.
  Ask for B on even positions and A on odd positions.
  Replace the mask at index two by U. Expect
  X = (n−1,0,1,0) and Y = (n,n,n−1,0).
  Then A alone is known modulo both n and n−1.
  This would improve the first predicted alias in
  the original plan by one.
* W=2n+1. Number the 2n data symbols from zero.
  Ask for A on every even index. Keep the first odd
  index A, make the next d−1 odd indices U and
  the remainder B. Expect X = (n,0,d,0) and
  Y = (n,n−1,n,0). The key cancellation is

      nY − X = n(n−1)(h+b) + (n²−d)a

  where h,b,a denote the counts of both, B alone
  and A alone. Seek a direct modular decoder.

### Approach to a converse

Represent a price as three nonnegative integers
(X,Y−X,n−Y) with sum n. Consider the four signed
double areas in the [additive criterion](collective-overlap.md#the-general-square).
Their positive mass is either an absolute area
or the absolute determinant of **two disjoint
differences**. Expect a bound of n(n−1) unless
two differences traverse the full length n along
two different coordinates. Then each joins a corner
to the opposite side. The remaining determinant
should be n²−rs for two integer distances r,s.
If a distance shares a factor with n, or both are
one, look for a common factor of the minors.
This predicts the d penalty for *any* four
integer points in the triangle.

The narrower width prohibits the corner X=n.
The other two corners would require a blank
and a perfect alternating mask. Test whether
interleaving a second mask in that alternating
one forces a degeneracy, using the identities
for pairs and nonadjacent symbols. Preserve any
counterexample and adjust the statements before
testing on pins.

### Evidence and resources

Use the [existing study allocation](collective-histogram.md).
Include charging, reset, both stop dates, scheduling,
possible stalls and number of **expanded TX bits**
in a comparison with the two-wire and crossed guards.
Until a public experiment
is separately registered, seek mathematical proofs,
raw guard tests and small exhaustive controls only.
The source and netlist of the device stay fixed.

## The triangle is sharp

[Least.triangle](../../Pinwheel/Collective/TallyTriangle.lean)
proves the full odd-width *numerical* prediction.
For **every** n ≥ 3 and every g ≥ 0,

    ∃ four integer prices (x,y) with x,y ≥ 0 and x+y ≤ n
        that distinguish every histogram of size g
    ↔ g < n² − d.

Allow the designer to pick all four prices independently.
For the candidate bills take x = X and y = n−Y.
Both this reflection and replacing X by C = X+Y
preserve equality of bills at a known total.
[Least](../../Pinwheel/Collective/TallyLeast.lean)
exists, is prime, misses n and proves every smaller
prime divides n. For the modular inverse in
[longRead](../../Pinwheel/Collective/TallyRead.lean)
one also needs n−d coprime to n−1. Any common divisor
≥ 2 would be coprime to n and divide d−1.

Here is the obstruction.

1. A table that succeeds at g ≥ n(n−1) needs a nonzero
   [primitive cofactor vector](../../Pinwheel/Collective/TallyPrimitive.lean).
   Its positive mass is at most n². Dividing by even two
   would give a collision. A separate argument handles rank loss.
2. In barycentric coordinates (x,y,n−x−y), if every
   coordinate difference of an edge is below n in magnitude,
   its [determinant](../../Pinwheel/Collective/TallyEdges.lean)
   against any other edge has magnitude at most n(n−1).
   Three prices with no short edge must all be corners,
   forcing divisibility by n of the four signed areas.
   This [bounds each area](../../Pinwheel/Collective/TallyFaces.lean).
3. For [disjoint edges](../../Pinwheel/Collective/TallyDisjoint.lean)
   spanning n along the same coordinate, n divides every
   price in that coordinate. Otherwise orient the two
   axes to give (n,0) to (0,r) and (0,n) to (s,0).
   The determinant is n²−rs. Each distance is positive
   and coprime to n by primitivity. If both equal one,
   the third coordinate is (0,n−1,0,n−1), also impossible.
   Thus [rs ≥ d](../../Pinwheel/Collective/TallyCorner.lean).
4. Positive mass is bounded by the largest absolute singleton
   or pair sum, since all four sum to zero. Pair sums
   are exactly the disjoint determinants up to sign.
   This proves the upper bound. The proposed longer prices
   attain it by a direct decoder. At fixed n all inverses
   can be computed before seeing any input.

This theorem concerns additive prices. It does not assume
a word generator, transmitter implementation or sampling margin.
The connection to masks and the stronger even-width converse
are separate obligations.
