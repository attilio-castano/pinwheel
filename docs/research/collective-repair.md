# When two cheap repairs conflict

[One guard](collective-cadence.md#the-cost-is-exact)
measures the cost of repairing a collective schedule.
Two guards can check two separate requirements. Can
a third guard be **essential** even when the first
two each report the loss of just one slot?

## Prediction before testing

Take periods k,d neither dividing the other. Let
L=lcm(k,d), g=gcd(k,d). The questions are about
losses on one word of arbitrary length. A loss is
the minimum number of open slots to close so all
runs of vetoes before a surviving opening have length
divisible by the period. Trailing vetoes are free.

Suppose the separate costs are at most a and b,
say a ≥ b with a assigned to k. Find α between 1
and L/g, congruent to 1 modulo k/g and 0 modulo d/g.
Write a−b = gu+r with 0 ≤ r < g. I predict the
**largest possible joint cost** is

    (L+1)b + αgu + r.

If k divides d, the joint cost is just the d cost.
For k,d incomparable, the larger cost gets the smaller
coefficient when several lifts of α are possible.

At each open slot number i from zero, let z be i
minus the absolute position of that slot. Any residue
z modulo L is possible by inserting vetoes. Write
A,B,J for the three running losses. Each loss either
holds or increments. It holds exactly when congruent
to z modulo its period. Thus a path in three dimensions
computes the losses without simulating the engine.

* At compatible prices A ≡ B mod g the integer
  αA+(L+1−α)B has those two residues. Try proving
  J is bounded above by this expression at **all**
  times. If the bound is tight and neither price
  increases, the joint guard must also succeed.
* The final prices might be incompatible. Consider
  the last compatible pair. Every remaining step
  increases at least one individual price. Maximize
  the bound plus the remaining individual increments
  over compatible pairs in the allowed rectangle.
* For tightness, try losing one slot in each observer
  at consecutive grants, then holding both still
  long enough for the joint guard to catch up. Try
  g losses at k alone for the unbalanced part. Need
  the absolute times to advance strictly. Test the
  effect of imposing an open tail on the maximum.

### Demonstration

At k=7 and d=8, list **only** the open positions in
each of two words of length 112, indexed from zero.

* One calendar has 1 and 56 through 111 open.
* The other has 7, 8 and 57 through 111 open.

Expect C=57, M(7)=M(8)=56 on both. On the first,
expect M(56)=56. On the second, predict M(56)=0.
That would be a factor of **57** between the worst
and best joint price at identical separate prices.
The second word ends with 55 consecutive open slots,
so check phase recovery in the physical timing model
before assuming the [automatic comparison](collective-cadence.md)
applies. Try appending a common suffix of extra open
slots, retaining the 57 versus 1 separation. Try
allowance one and N=166 credits on the fast observer,
with all three slow observers funded to kN'=168.
Choose transmitter masks so nobody need have either
of the combined inputs.

### Validation

Seek machine-checked inequalities and a constructive
family of extremizers. Use a separate search over
the residue transitions and brute force on raw grants.
For periods through 10 and individual bounds through
six allow 20 minutes of single-thread search and
1.9 million states per partition. Include the boundary
cases, check larger pairs constructively and price the
realized calendar length. Use at most 60 million raw
ticks. Public pin tests, if pursued, fall under the
cadence allocation.

### More than two observers

Extend the residue method. For pairwise coprime periods
d_i > 1 write L for their product. Let e_i in [1,L)
be 1 mod d_i and 0 modulo every other period. Predict
the maximum joint loss at separate bounds a_i is
**Σ e_i a_i**. The weighted sum tracks all relevant
residues. For a construction try a frame of length L
opening just its last e_i slots. The joint guard might
reject them all. The d_i guard should lose just the
first and every other individual guard should use
them all. Try the three periods 3,4,5 with e_i=40,45,36.
One lost slot each might hide **121** simultaneous
losses in 180 positions. Compare to open positions 1
and 60 through 179.

For general periods and budgets keep the largest
joint loss at each exact vector of separate losses.
The update in the joint loss should be nondecreasing
for a fixed residue. When all separate prices stay
put, the free repetitions at that vector can continue
only up to the next solution of the simultaneous
congruences. Seek a terminating optimum algorithm,
a realizing calendar, and an independent finite check.
Keep within the host limits above. This also suggests
the question of [independent programming](collective-spectrum.md).

## First boundary correction

`build/collective/repair-sweep-01/run.log` stopped
at k=d=1 with both bounds one. The proposed
implementation allowed one joint loss. The search
found none. Stride one can take **all** grants on
every word. Thus the maximum at (1,1) is always zero.
For equal periods above one, repeat grants at a wrong
residue up to the smaller allowance. For strict
divisibility, one can force any number of losses
at the larger period and none at the smaller one.
Each new opening can use the next requested residue
of the smaller modulus while avoiding the larger
observer's requested residue. Try the corrected
boundary cases under the same allocation.

## Finite check

[The search](../../scripts/collective/repair_search.py)
explicitly keeps every reachable triple (A,B,J). It
traverses all grant residues, discarding only moves
above an individual allowance or to a known state.
After the correction, `repair-sweep-02` reached
130,476 states over 55 period pairs through 10
including equality. The largest partition held
13,223 states. The formula gave the correct maximum
for all 2,695 pairs of bounds from 0 to 6. At
incomparable periods the [constructor](../../scripts/collective/repair.py)
met both individual bounds exactly and used as
many grants as the joint price, the minimum possible.
Its longest test calendar had 1,080 positions.

The compressed solver stores one greatest known J
per tuple of individual prices. It reconstructs
witnesses for all 672 tested triples of distinct
periods in 2…10 with each allowance one or two.
These were checked as feasible and against the
weighted bound in the pairwise coprime cases.
This is not an exhaustive independent search over
all triple optima. The full run took 1.57 seconds.

[Host tests](../../test/test_collective_repair.py)
enumerate actual repairs through length eight and
use the earlier optimum subsequence semantics as
a separate oracle for larger witnesses. They include
both 57 versus 1 and 121 versus 1. They passed after
adding the stride-one regression. The [autonomous
test](collective-cadence.md) will have to fit exact
word lengths, guards, starts, RX and terminal states.

## Upper bound for every word

For [each next opening](../../Pinwheel/Collective/RepairStep.lean),
the period-k observer uses it if k divides v+A, with
v the preceding veto count and A its current loss.
Otherwise A increases by one. There is no need to
track physical phase separately in this abstract
argument. The proof derives this rule from the
service optimum.

Put β=L+1−α. [Bézout](../../Pinwheel/Collective/RepairExistence.lean)
gives 0 < gα < L, d | gα and k | gβ.
On **every** prefix the prices satisfy

    J ≤ αA + βB − (α−1)(max(A−B,0) mod g).

The [penalty](../../Pinwheel/Collective/RepairWeights.lean)
is useful even when B can exceed A during a run.
Raising A increases the bound by at least one.
Raising B does too, since β ≥ 1+(α−1)(g−1).
Thus a new joint loss can only violate the bound
if tight and both individual prices stay fixed.
Then g divides A−B and the penalty vanishes.
Both k and d divide α(v+A)+β(v+B), hence L
divides v+J. The joint price stays fixed too.
Monotonicity allows using caps instead of final
prices. [Weights.upper](../../Pinwheel/Collective/RepairUpper.lean)
specializes the result to b ≤ a. Swap the roles
of the two periods for the opposite order.

## Exact price and an attaining calendar

[Apart.sharp](../../Pinwheel/Collective/RepairSharp.lean)
gives the upper bound and an attaining calendar with
**exactly** a and b separate losses. It has exactly as
many openings as the joint loss, the fewest possible
for this price. For b=1, a=1, the factor L+1 needs
no assumption of coprimality.

* Repeat [this pair](../../Pinwheel/Collective/RepairPair.lean)
  b times. Sort the periods. In positions 0,…,2L−1
  open k, d, and L+1 through 2L−1. By the end,
  each small observer has lost one and the joint
  observer has lost them all.
* Repeat a length-L frame with the last gα slots
  open u times. In [one such frame](../../Pinwheel/Collective/RepairParts.lean)
  the observers lose g, 0 and gα respectively.
* If r is nonzero append d vetoes and r openings.
  Period d can take these. Both other observers
  initially have at least g steps left to wait.

The first two parts [reset](../../Pinwheel/Collective/RepairClosed.lean)
at every boundary. The last can leave a wait pending.
This gives length 2Lb+Lu, plus d+r if r>0. The
theorem allows an arbitrary final phase. Appending
more openings to the last part could change its price.
There is no optimality claim for length here. The
proof constructs the bits mathematically. The Python
constructor and pin programs are separately tested.

Next test [total duration](collective-packing.md).
The minimum number of openings still leaves the
choice of how to space them.
