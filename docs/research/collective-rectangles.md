# Pricing the readout of two winning labels

[Checkpoint listeners](collective-checkpoints.md)
can stay eligible exactly when each successive
label is acceptable. That makes them physical
candidates for evaluating a table of a pair
of winners. How much **time** can replace
**wiring and state** in this particular protocol?

## Comparison

Force a first and second independent label x,y.
Use a high prefix to distinguish their ranks.
Initially give each label a private position
among n columns and reserve a stop position.
Charge for that width. A checkpoint on the two
rows computes the rectangle A × B, with arbitrary
subsets A and B. No local record of a winner.
Allow any label code in lower bounds. Assume
all n² pairs are possible. With sorted inputs
drawing from the same range that needs proof.

After two rows, have the surviving listeners
make **non-destructive** offers on A in static
groups, one group per slot. No B. Each group
yields the OR of its rectangles. All other
ports are silent. Measure the parity of those
groups using one meter table. Thus we compare:

* One OR slot, possibly many simultaneous
  listeners, positive polarity.
* One listener per slot with parity readout.
* Intermediate fixed groups. Count each
  programmed offer separately if a listener
  occurs in several groups. Also count the
  actual devices. One preloaded question per
  listener. Keep blank slots in the price.

This is a restricted experiment. The known
host can compute a two-label function directly.
There is no claim this is the best way to do so.
The electrical question is whether one collective
can **consume** the surviving states of another
in the same installation. Try compact codes,
more than one contender for each rank, and an
example where the choice of winners matters.

### Predictions

Take n = 2^b, b positive. Let I be inequality
of the two labels and P be the parity of their
coordinatewise AND. For ordinary positive OR
and plain XOR of rectangles, try to prove:

| Table | All speakers together | One per parity slot |
| --- | ---: | ---: |
| I | first r with choose(r, floor(r/2)) ≥ n | n |
| P | n−1 | b |

At 256 labels, these predict 11 versus 256
and 255 versus 8. A previous estimate of 255
for the inequality parity column would allow
a free input-dependent offset. That changes the
interface. Keep eligibility, an individual
relay's charge and a parity of public offers
distinct.

The OR count is Boolean rank, as in
[Haviv and Parnas](https://arxiv.org/pdf/2203.13073#page=2).
A parity of rectangles instead uses rank over
the two-element field. For the inequality OR
bound try the [antichain result](collective-handoff.md).
For P in the OR column, no all-one rectangle
should cover more than n/2 pairs, with each
nonzero row attaining it. Derive that inequality
and a bound for mixed groups using the orthogonal
sign matrix H(x,y) = (−1)^P. For context see
[the discrepancy method](https://theoryofcomputing.org/articles/v018a019/v018a019.pdf#page=2).

### A possible interpolation

Fix m between 1 and b. Split b coordinates
as evenly as possible into m blocks. Use
one OR per block for its own P, then parity.
Predict a total of about m(2^(b/m)−1) offers.
Could clever overlapping rectangles or reused
listeners do much better?

Try a signed expansion. If z_j is the number of
votes in group j, multiply the functions
1−2z_j. Their product has the correct sign and
absolute value at least one. In the expansion
every monomial is another rectangle. Use the
Hadamard discrepancy bound on each, then a
weighted Cauchy inequality. Compare the sum of
absolute monomial values with the absolute
value of the original product at each pair.
Test a universal constant-factor bound. Record
which resource the proof prices.

## Plan and limits

Start at `81137232` with the proof budget of
[checkpoints](collective-checkpoints.md#scope).
Use the established Lean modules for the slot
semantics, antichains and rank. Develop missing
finite arguments without changing dependencies.
Use `rectangle-*` attempts after earlier replays.
At most 1.8 million live states per search,
50 million transitions per partition, 20
minutes CPU. Enumerate the small tables and
all inputs for the eight-bit target. Check
slot and raw phases separately within 50
million raw port-ticks per attempt. Set pin
budgets after that. One main run at a time.
No claim of a new combinatorial invariant,
speedup over a host with the values in hand
or physical timing.
