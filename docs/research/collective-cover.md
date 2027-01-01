# Can two schedulers repair their own disagreements?

The [parallel composition test](collective-sharing.md)
is deliberately strict. The question now is how
to use an intentional one-way dependence. Start
from `f0b98dca`. Try the existing
[priority filter](../../scripts/collective/flow_repair.py)
twice, for two providers of the same jobs. Each
has its own set of requests and its own conflicts.
Both must keep exactly the grants they would have
made alone. For example, two sites can independently
decide how to cover a production shift with their
local equipment. A reservation is provisional until
we know about double booking and omissions.

1. Give each provider one voting time. Determine
   whether a program using only the early time can
   run on the late time instead without changing
   its decisions. Try to prove a general condition
   independent of the priority algorithm. Challenge
   it with an expiration.
2. In the same slots attach a third, passive bank.
   Job j listens to both providers' decisions at j.
   Let the meter observe both votes in these slots.
   Try to check **exactly one reservation for every
   job** in one extra slot. Also try to run a third
   assignment on just the missing jobs with no
   intervening read. Determine what we know about
   each job, and what information has been lost.
3. Test the price of knowing what nobody did. Try
   to prove a lower bound for initially ready passive
   records, kept markers and an arbitrary continuation
   of those records. Pay attention to the asymmetric
   roles of phases 4 and 6. Challenge any lower
   bound that only applies without a meter, under
   fixed direction of communication or with private
   inputs already distributed to many different sites.
4. Compare serial and simultaneous scheduling, a
   direct controller with access to the inputs, two
   separate links and the option of bringing grant
   lists to a common host. Pay for input placement,
   commands, private and public connections, clocks,
   the single result bit, time and tolerance. Include
   a degenerate case where checking only for duplicate
   grants suffices.

## Comparison

Use the existing [small comparison limits](collective-language.md#comparison-contract)
and [sharing contract](collective-sharing.md#contract-to-test).
One proof thread while the calendar is in flight.
Use the existing composition, priority, tap, packet
and replay machinery. Enumerate small input spaces,
check every boundary and both sets of charges,
and run independent raw-clock and timing controls.
Keep a separate connected decision for later, after
seeing costs. No hardware change.
