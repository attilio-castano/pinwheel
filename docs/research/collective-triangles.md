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

### Certified lower bound

The kernel checked the exclusion at `579d292d`. Start at
[ProductLimit](../../Pinwheel/Collective/ProductLimit.lean) and the
[unconditional witness](../../PinwheelWitness/Product.lean).

| Theorem | What the listener may use |
| --- | --- |
| `sufficient` | A new A after the fact is equivalent to access to BC |
| `productIff` | Exactly the lengths k ≥ 7 allow recovery of BC |
| `answersIff` | Exactly the same lengths answer all queries A |
| `oneListener` | Even masking the record with one's own A still requires k ≥ 7 |

Lean uses a further filter. A weight-four invertible mask has exactly
16 submasks. Its 16 possible partners must fill them. A reserved
submask must therefore occur in its six projections with the invertible
partners. [ProductPacking](../../Pinwheel/Collective/ProductPacking.lean)
checks this and steps 1–3 above. [ProductSelection](../../Pinwheel/Collective/ProductSelection.lean)
takes the earliest extension of a partial family among **all**
completions still possible. Swapping adjacent positions preserves
multiplication recovery. A swap that fixes the partial family as a set
cannot move this new label earlier. The swapped completion itself would
have been available. This proves the symmetry reduction at each step,
without an external certificate or assumption about the order of
matrix labels. The right family needs no symmetry test.

The [finite search](../../Pinwheel/Collective/ProductSearch.lean)
reduced to false in the kernel in about 23 seconds on this host
(`build/collective/product-proof-07/build.log`). Python's unreduced
run is independent (`product-bound-01/full.log` under the same root).
An earlier proof for the weaker count-only model is still useful.
[TriangleDecoder](../../Pinwheel/Collective/TriangleDecoder.lean)
through [TriangleRank](../../Pinwheel/Collective/TriangleRank.lean)
force parity decoding and then a linear rank contradiction without
searching families of labels.

### The actual code

Write a,b,c,d for the four bits of a matrix, in row order. Compute
u = b ⊕ d, v = c ⊕ d, w = b ⊕ v and z = a ⊕ w. Send a,u,v,w
followed by b,c,z rotated left by zero places for A, one for B and
two for C. AND the streams position by position. The parity of the
seven results gives the trace of ABC over the two-element field. This
is a change of basis of Strassen's construction. The
[encoder](../../scripts/collective/triangles.py) includes a search
over changes of basis. See [Ikenmeyer and Lysikov](https://arxiv.org/pdf/1708.08083#page=2)
and [Grochow and Moore](https://arxiv.org/pdf/1708.09398) for the
mathematics behind the seven multiplications. The question here allows
nonlinear local encodings and nonlinear decoding of a whole transcript.

Run all three transmitters to get one answer by timing. Or omit A,
keep the seven AND bits, and run the **same** last dot product locally
with any later choice of A. Four one-hot queries recover the four
entries of BC in transpose order. A fully interactive protocol or a
protocol revealing other information about B,C is outside this lower
bound. So is learning the integer product from the full bitmap.

[TriangleMinimum](../../Pinwheel/Collective/TriangleMinimum.lean)
also proves that eight positions are necessary and sufficient to
recover the exact integer triangle count from a common duration. There
are eight attainable answers, 0 through 6 and 8. A seven-position code
would have to use every count exactly once as a code for an answer.
Using an all-on triple and a zero-count triple forces the readout at
zero to be zero. Then any position witnessing one of the eight isolated
triangles cannot witness a different one. Mixing their edges would
otherwise produce a false triangle.

```sh
lake --no-cache build PinwheelWitness.Product
python3.12 -B -m unittest test.test_collective_triangles
```

### Next experiment

Capture BC with the unchanged duplex stream. Try seven data bits and
one trailing release bit. The sampler sees two clocks into the past.
Can the three-clock cell sample the previous bit, tolerate a one-clock
path variation, and deliver the result as an ordinary RX byte? Can four
such products fit in one 32-bit read when four literal products would
require two? Charge the last drain bit to both designs. Try a
two-clock negative control. Use the existing [local budget](collective-intersection.md)
and up to 60,000 of its remaining RTL chip edges.

### Readback result

[EchoCell](../../Pinwheel/Collective/EchoCell.lean) through
[ProductRecord](../../Pinwheel/Collective/ProductRecord.lean) give
a second protocol. All chips, including the listener, use
`0x80c00000001` followed by halt. The listener always transmits
ones. Preload the two queues, including a trailing one. At a
boundary tick t the next two clocks drive the data, then the
boundary at t+3 releases the output. The sample at t+1 sees raw
tick t−1, the end of the **preceding** bit. Either driven clock
gives the same result, so each path can independently vary between
zero and one tick. Drop the first idle sample. The last release
recovers the final data bit.

`Record.multiplyAll` starts with synchronized boundaries, a loaded
TX queue and shifter, RX space, ideal resolution and the initial
idle sample. It proves completion without stalls and recovers
each product from the exported prefix, RX queue and shifter. Seven
XORs recover the four entries from each seven-bit record. Nine
products exactly fill one 64-bit transfer including the drain.
The proof does not derive those launch conditions from SPI packets.

[Public pin tests](../../scripts/collective/matrix_pins.py) at
`62f719d1` exercise the launch separately. In the simultaneous Lean
source run `matrix-source-01`, all three parties gave correct
answers to every one of the 16 later queries for every pair in the
batches below. This includes a third chip without either operand.

| Products | Packed raw end | Literal raw end | Packed warm clocks | Literal warm clocks |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 361 | 385 | 1,234 | 1,234 |
| 4 | 424 | 529 | 1,234 | 1,234 |
| 9 | 529 | 769 | 1,482 | 1,730 |

The stronger literal baseline samples the current bit at stride six
to give the same one-clock allowance. It needs no drain and places
the last eight TX bits in the first receive request. Thus four products
tie once the hosts are charged. Nine save a complete 248-clock exchange.
Add 736 clocks once for cold installation with three parallel quad ports.
The comparison fixes receipt of the product by all three parties.
It does not establish a minimum for batching or for other interfaces.

With a two-clock delay from both contributors to the listener,
identity times identity gave the listener zero despite successful
receipts (`product-late`). In preparation, the wrapper for
`matrix-pilot-01` failed to assign a shell variable after writing its
log. The direct decoder in `matrix-pilot-02` used the wrong index
stride. The corrected adjacent-bit version passed all 256 input pairs
and 16 later queries for both decoders in `matrix-pilot-03` and the
unit test. The logs and source traces under `build/collective/` are local.

## How the duration program scales

Use n = 2^d vertices per part. Each owner splits its private table
into four quadrants. Form the seven combinations above on entire
quadrants, then repeat on the smaller squares. Coincidence of
adjacent indices factors over their bits. The same calculation on
each bit proves that the output is correct. The result uses
\(7^d\) positions and \(4(7^d-4^d)/3\) local XORs per owner.
Literal enumeration uses \(8^d\) positions, no local XORs, and also
returns the integer answer. These constructions do not establish
optimality for d > 1.

The simultaneous Lean [source cases](../../scripts/collective/triangle_pins.py)
at `5f54c307`, `triangles-source-01`, include three graphs with
n = 2 and two with n = 4 for each program. Here are the longer cases.
BUSY is measured from each launch. Warm time includes that launch and
the refills and release. Add 736 clocks once with parallel host ports.

| n | Positions | Triangles | Active positions | BUSY fall | Warm clocks | Local XORs each |
| ---: | ---: | --- | --- | --- | ---: | ---: |
| 16 | 4,096 | 235, 236 | 235, 236 | 21,052, 21,053 | 25,159 | 0 |
| 16 | 2,401 | 235, 236 | 257, 254 | 12,599, 12,596 | 14,989 | 2,860 |
| 32 | 16,807 | 2,174 | 2,038 | 86,410 | 101,425 | 21,044 |

Changing only the last edge of C flips the answer in the first
two rows. The faster parity calculation uses 249 commands across
three ports for the two runs including installation, down from 405.
It still transmits far more than the raw 768 input bits. The shorter
interaction helps if choosing between these two wire programs.
Local arithmetic and centralized gathering can change the choice.

[Changing the owners](collective-ownership.md) tests what happens
when one more party must approve A's edges. The exact answer in
positions depends on who can combine which bits before transmission.
