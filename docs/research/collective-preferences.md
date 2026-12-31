# Choosing a certificate with a credit

Start from the [two returns](collective-hall.md) at `763b3064`.
Instead of always asking for both extremes, give each job
one private preference bit. Let each choose **one** of the
two local rank values c and c+1 on a common return path.
Keep every actual award unchanged. No host sees the other
preferences. No host adapts its commands during the run.

## Mathematical targets

1. Does every preference word give a tight set? Can every
   tight set be produced? Test a stronger claim. The map
   is a monotone retraction and the result is the unique
   tight word lexicographically closest to the input when
   reading from the last job to the first. Compare with
   least disagreement by count. Seek an unbounded gap.
   Try the proof for arbitrary Γ-free masks.
2. How expressive is the family of valid sets? A full
   matching suggests an implication from each requester
   to the owner of every window it accepts. What if
   there is slack, more than one award, or a short job?
   Find the exact free choices after removing forced
   rows and identifying rows with identical membership.
3. For positive quantities in deadline order, conjecture
   that the answer families up to isomorphism are precisely
   the ideal lattices of posets whose principal ideals are
   consecutive in some common order. Compare [Paul and
   Ghosh, §2, Theorem 2.2](https://pdfs.semanticscholar.org/f0be/dc08cd7c6d3284859f7716a1309c79c5421c.pdf#page=3)
   on interval catch digraphs. Are there small obstructing
   posets? What changes with non-interval masks or a second
   communication phase?
4. A balanced market could itself be a logic program. Take
   one unit per row, every slot usable, every schedule
   perfect. Compare a row's result with AND and OR of
   preference bits, including nested formulas. Can we make
   a nontrivial decision without changing the allocation,
   the optimum or any TX or RX data? Compare with
   [programming the holds directly](collective-timed-formulas.md).

## Experiments

Validate against independently listed subsets on small
markets. Try all labelled posets through order 5 or 6 by
enumerating topological orders or symmetry representatives.
Check ideal closure and projection on all small inputs.
Up to two million live states per partition. Pulse-level
evaluations limited to 100,000. Use the same one-search
rule and single-threaded development proofs as before.
Allow up to four million source edges for a new experiment
including pilots, under fresh names in `build/collective/`.
Prefer two-word images, fixed links and deadlines and
local changes to a single START count. Charge ports,
commands, clocks, public timing and all auxiliary masks.
Decide on any RTL and functional cell replay separately
after the source results. Keep the guard-03 release and
candidate files fixed. No physical or external actions.
