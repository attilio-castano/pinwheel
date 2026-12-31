# Even deciding whether a team exists

The [count](collective-teams.md#a-limit-reached-by-counting-switches)
is sensitive to each switch. The much easier question
“does **any** plan work?” loses that property. We wanted
a fair comparison for a priority selector or a yes/no
detector. Use the same first-match listener, including
both polarities. For ten plans, 24 roles and two
independent volunteers per role, it must still inspect
at least **461,608** tests in the worst case. The
[priority compiler](collective-timed-formulas.md#one-changed-start)
can give the actual winner within 2,834 cold clocks in
the paired examples. Those clocks include 494 processors
operating in parallel. This is a separation between two
types of interaction with the same private bits. A
processor allowed to retain multiple observations can
already answer by scanning roles.

This page gives a written proof, separate from the Lean
[parity theorem](../../Pinwheel/Collective/PassiveCount.lean).
The [arithmetic and small checks](../../scripts/collective/team_passive.py)
are executable. Use

```sh
PYTHONPATH=scripts python3.12 -B -m collective.team_passive
python3.12 -B -m unittest test.test_collective_passive
```

## A distribution of live roles

Take p ≥ 3 plans, q roles per plan, two private bits per
role. Extra volunteers may be fixed off. In each role
select a representative by an independent fair coin and
set the other bit to zero. Give plan i a number hᵢ of
live roles, between 3 and q. The vector of numbers is
independent of the coins. Draw the hᵢ live roles uniformly
without replacement in each plan, independently given
the vector. The representatives of these roles remain
free. All other representatives are one.

Every restriction still has both answers. The first
test that can possibly match must have a **fixed answer
on all its matches** under that restriction. Every earlier
test misses on all completions. Bound the chance of this
happening to a given test, then sum over tests. This
works with an arbitrary function of the first match and
an arbitrary answer after the last miss.

Each line is high on a conjunction of private literals.
Two high tests together are one conjunction C. Mixed
polarity gives C and a disjunction D. With two inverted
lines, keep one witnessing literal from each of their
disjunctions. At most two free bits have been set. One
can finish a plan untouched by them, or give every
plan a missing role. So that test cannot be first.

## A test that certifies success

Say C prescribes M ones. If it prescribes two different
ones in a role it never survives. Otherwise the coins
must match all of them, with probability 2⁻ᴹ.

After seeing the coins but **before** choosing live
roles, pick one positive literal of D on a representative
that C does not forbid, if any. Consider the completion
using only the fixed ones, the prescribed ones and this
one extra bit. Whenever a match is possible this too is
a match. It satisfies the positive witness when present.
When absent, minimizing the free ones preserves any
satisfying negative witness. For C alone omit the extra.

Thus to force success, the live roles of some plan
must lie entirely among at most M+δ designated roles.
Here δ is 1 for mixed polarity and 0 for C alone. Given
the coins, let mᵢ count designated roles in plan i. For
a fixed hᵢ the probability of this containment in that
plan is binom(mᵢ,hᵢ)/binom(q,hᵢ). Use a distribution
of the hᵢ invariant under permutations of the plans,
with common marginal H. For any h ≥ 1,

```text
Σ binom(mᵢ,h) ≤ binom(M+δ,h).
```

The left side counts just subsets contained in one
plan. Taking expectations after the union bound, the
success probability for any one test is at most

```text
max over M ≥ 0 of 2^(-M) E[ binom(M+δ,H) / binom(q,H) ].
```

Terms with too few designated roles are zero. For fixed
h the ratio at successive n = M+δ once n ≥ h is
(n+1)/(2(n+1−h)). Stopping at twice the largest h is
sufficient, even if some values of M are impossible.

## A test that certifies failure

Think of D as the failure of a conjunction B. In
each plan one of these local events must occur.

1. C can hold locally but cannot hold with the plan
   full.
2. C and the failure of B can hold locally but cannot
   hold together with the plan full.

Indeed, start at a match. If B already fails outside
the plan, all local C completions must fail to fill
the plan. Otherwise the failure of B has a witness
inside it. If C alone is used only case 1 is available.

Fix one plan, h live roles. Put a = h/q and
b = h(h−1)/(q(q−1)). I claim the union of both events
has probability at most a. Conditional on all coins,
let N be the roles whose representatives C forbids.
Any surviving C needs N entirely live. If N is nonempty,
the probability is at most a, and at most b if two
or more representatives are forbidden.

When N is empty and C survives, C holds at the full
assignment. For case 2, B must hold there as well.
The **positive** requirements of B must all be on
selected representatives and at least one such role
must be live. Otherwise B would hold everywhere that
C holds. With no requirements, or two different
positive requirements in one role, this extra case
is impossible.

Suppose B has positive requirements on d ≥ 1 distinct
roles. Fix all coins outside these roles. If C bans
a chosen representative outside, or both volunteers of
any role, N is always nonempty. Otherwise there is just
one pattern of these d coins for which case 2 can add
anything. It must select the d required representatives.
If C forbids any of them we are done. If it forbids
none, this pattern has probability of a forced failure
at most

```text
a + (d−1)(a−b).
```

Count the first role being live and, for each other
role, it being live while the first is not. We can
pay for this excess with other equally likely patterns.

* For each of the d−t roles where C permits the other
  volunteer as well, switch just that coin. Now N is
  empty and B misses a positive requirement. Neither
  event holds. This saves a.
* Among the t roles where C forbids the alternative,
  switch any two coins. Two forbidden representatives
  now require both their roles to be live, saving
  at least a−b.

These are d−t+binom(t,2) ≥ d−1 distinct patterns. Each
saves at least a−b. Every other pattern costs at most
a. This proves the claim. Conditional independence
across plans now gives the bound

```text
E[ ∏ (hᵢ/q) ].
```

This improves the initial estimate that gave away an
entire plan to a mixed-polarity test.

## Numbers

For fixed h = 6 at (p,q) = (10,24) the new bounds are
298,326 tests with either polarity, 596,651 with conjunctions.
Improve them by choosing exactly k plans uniformly to
get seven live roles, the rest six. Mix adjacent k
values so the success and failure bounds coincide.
The same M maximizes the success term at both endpoints
of the chosen interval, so it maximizes it throughout.

| Tests | k | Probability of using k+1 instead | M | Reciprocal of largest mass | Lower bound |
|---|---:|---:|---:|---:|---:|
| Either polarity | 5 | 18538950/60611167 | 11 | 7758229376/16807 | 461,608 |
| Conjunctions | 2 | 76458/162361 | 12 | 665030656/931 | 714,319 |

These are feasible distributions. Global optimality of
the distributions or the bounds is open. The independent
truth-table check covers every ordered pair of signed
conjunctions through three roles including contradiction.
For three roles, 532,900 pairs per live count reach
maximum local failure masses 8/24, 16/24, 8/8 for
h = 1,2,3 respectively. The first local packing bound
for parity is also attained, at 8/24.

For a family take p = h+1 and q = 4h, h ≥ 3. Since
binom(4h,h) ≥ 4ʰ by partition into h sets of four,
and binom(M+1,h) ≤ 2ᴹ⁺¹, the lower bound with
both polarities is at least 4ʰ/2. The formula compiler
needs h+1 guards and 4h(h+1) transitions. This is
exponential in the square root of the number of
private bits. Only the mathematical models scale
indefinitely. Finite cell widths, clock periods and
physical fan-in limit a direct instantiation.
