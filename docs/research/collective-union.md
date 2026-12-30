# What can the union of private requests program?

## Experiment

A sender holds a subset of a finite set of requests. Everyone
uses the same encoding. We want the delivered **program** to
depend only on which requests appear anywhere, regardless of
order, grouping, overlaps, multiplicity or the number of senders.
No host gets the union before choosing what to transmit. The
[one-question construction](collective-choice.md) can select two
arbitrary transitions. Can we replace the two outcomes by
**a different operation for every set**?

At each tick, a sender lowers a wire iff some request in its set
belongs to a specified mask, with optional constant ticks. Thus
in pass polarity the combined word is a bitwise OR, a map that
preserves unions. Allow arbitrary masks. Emphasize the case
where each position uses a single request. Permit a receiver to
keep a hidden phase until the end of the whole program. Charge
program bits, clocks, matches, input preparation, startup,
number of devices, timing tolerances and readout. A large
lookup table can hide exponential work.

Compare the [unchanged crossed guards](collective-feedback.md)
and [the proposed single guard](collective-retry.md). An
algebraic construction for the latter cannot count as an
existing Pinwheel demonstration. Keep RTL and the entry untouched.
Start with ideal aligned raw ticks. Test a selected protocol on
the existing replay path if it fits the stated limits.

## Conjectures to challenge

1. Suppose every final action is a permutation. Does a common
   charge restrict the resulting group program? Check sign,
   thresholds and examples that vary a price. If the total of
   all possible starts is allowed to vary, is its monotonicity
   on comparable sets the only condition? Check joins of
   incomparable requests too.
2. Can a transition merge two states only if **every** request
   is represented? Explore a run of passing samples with a
   break anywhere. For the proposed retry, a whole turn of
   passes leaves the spare phase intact. Zeros can restore the
   represented panel early. Try separating these cases at the
   end, while preserving every distinction on proper subsets.
   Seek both an exact construction and a lower bound when prices
   are fixed. Compare against independently testing every input
   pattern by unanimity. That comparison requires different
   information at the senders.
3. Seek a small working demonstration of a distributed decision
   such as coverage, an exact set comparison, an exclusive
   assignment or committing a tentative update on full coverage.
   Report any intermediate values exposed to the participants.
   Show what changes when only one sender changes only one bit.
   Compare to deterministic serial broadcast under an explicit
   communication model, and to a conventional local decoder
   with the same bus access.

Start from `3a2c09ae` and use the [local limits](collective-protocols.md#initial-allocation).
Keep bounded searches to at most two million live states per
partition and record transient attempts in fresh directories
under `build/collective/`. Use Lean for the structural arguments
and independent raw checks for example programs. Start with
source-only trials. Before any new replay on the unchanged chip,
fix the expected traces, controls, comparison and resource budget
here. No layout or physical claims.
