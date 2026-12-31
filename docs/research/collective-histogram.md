# Two stop times for a joint histogram

The [short tour](collective-five.md#is-balancing-both-counters-the-expensive-part)
gave an unexpected second statistic. Let g positions be public.
Every sender can supply role A, B, both or neither at each position.
A position's joint offer is the union over senders. Can we recover
the entire four-bin histogram from **two BUSY falls** while using
the state of the two guards as an independent register?

## Plan before testing

Hold the crossed guards, four-clock symbols, open-drain fan-in and
common timetable fixed. No changes to the core. No host decisions
between start and finish. Absolute stop times are relative to the
known data boundary. Compare with two role bits per position and
a local histogram, a known-phase program, and the simpler
[coverage fold](collective-union.md). Charge all transmitted
symbols and service requirements. No electrical or device-speed
claim. Use the existing local [limits](collective-protocols.md#initial-allocation).

1. Take one tour five times. One C fee vector over joint results
   AB, B only, A only, empty is (205, 200, 204, 197). E is
   (108, 107, 107, 107). Test the two resulting linear equations
   for joint counts. Predict the first alias. Keep an arbitrary
   five-valued register live across the whole scan. Use the
   [terminal decoder](collective-readout.md) to recover it.
2. Trade the free register for a count modulo five. Alternatively
   choose a different tour or a product of tours. For any returning
   step with four possible pairs of scalar costs, express the
   shortest nonzero integer relation preserving totals in terms
   of the three column differences. Derive the largest identifiable
   batch with known g, both with and without a rotating phase.
   Prefer exact bounds. Look for an economical way of carrying a
   coarse result and its arithmetic remainder at once.
3. Search the host recurrence for schedules within one public
   transfer. Compare the maximum unambiguous batch and total
   communication, with and without a preloaded phase. Try the
   minimal E tours, pairs of independent E and C charges, and
   all one-request words up to a stated width if tractable.
   Try treating both charge channels as outputs without requiring
   either of them to be a particular count. Seek an explicit
   gain from mixing the counters. Preserve every failed boundary.
   Check the decoded bins independently. Include phase and fee
   predictions at the raw clock recurrence before pin work.
4. Budget up to 30 minutes of single-thread search for this
   arithmetic and recurrence study. Stop before 1,950,000 live
   records per partition. Use exact integer arithmetic. For raw
   controls exhaust short cases and test selected longer ones
   under 100 million raw guard ticks. Register public experiments
   separately before launching them. Keep all attempts local in
   fresh directories.
