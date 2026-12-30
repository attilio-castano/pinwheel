# Computing through the same data wire

## Experiment

Can a reply become the next query without a host round trip,
a separate conductor for each stage, or an instruction that
branches on a mismatch? Try a single wire with a guaranteed
low **one clock after** every data sample. Low at the sample
means true. Other times carry no data. All participants either
sink or release. Work in pre-edge time on one ideal clock.

* A listener waits for low at each selected position. A hit
  leaves it on time. A miss delays it by one clock. This
  displacement should persist across every following test
  because the next low at that displacement is guaranteed.
* Emit a low pulse at a later data position. Only an on-time
  listener can affect the data. A late one sinks on the already
  low recovery clock. This computes a conjunction. **Move the
  output one clock earlier** and only a late listener can affect
  the data. That would give NAND on the same wire.
* Combine simultaneous replies by OR. Let downstream listeners
  use the same rule. Try to generate every recovery low with the
  boundary of the requester's regular duplex TX instruction.
  Use its RX path for the transcript, including any dummy bits.

The baseline is [a programmable truth table](collective-table.md)
for two operands, and [feedback](collective-feedback.md) for a
serial state. Here ask about a circuit of rising depth. Charge
the gates, host ports, program words, elapsed clocks and every
external bit. The wire can reveal intermediates. Check whether
programmable waits could give a smaller implementation than
assigning an instruction to every literal and every output.

Start from `741f932f`. Derive a compositional no-interference
rule in Lean, with timing and program space conditions. Compare
Boolean evaluation, an event model, ordinary uploaded words on
the full simultaneous session and selected RTL and guard-03 replay.
Check all local Boolean choices, deliberate timing controls, a
multi-stage circuit, reuse and a problem with many participants.
Retain counterexamples to the operating envelope. Use the
[local allocation](collective-protocols.md#initial-allocation)
and [pin runner](collective-protocols.md#replay) with the
[partition check](../../Pinwheel/Collective/Bank.lean). Begin with
small source checks. Budget up to 1.5 million additional RTL chip
edges and a shorter gate check once the five-state run finishes.
Stop on unexplained disagreement or resource pressure. Keep
generated receipts local. The chip and the entry stay fixed.

## A stronger test with live payloads

A pulse per output would fit a fixed truth table. Try using the
**unmodified burst TX** itself as the conditional output. Align
the first clock of every body with a data sample. Set that
transmitter's boundary to release. If the whole burst starts
one clock late, every sample should see a released boundary
instead of data, even if every transmitted bit is one. This
reverses the requester's convention, which samples at the end
of its own TX body and forces a low boundary.

Let source i stream row i of a Boolean matrix. Its only test is
whether bit i of the incoming vector is set. The union of selected
rows is the vector-matrix product. Try several consecutive
products, changing **all** the matrices and the query without
rewriting instructions or using data-dependent host commands.
A final single-column matrix asks whether there is a path.
A missing or mistimed boundary could also make the communication
appear successful while computing the wrong graph. Compare with
separate simultaneous messages to a collector and with an ordinary
distributed broadcast/reduce algorithm. Charge any clocking,
initial and terminal symbols and any extra stages. Use the
same acceptance tests and budget as above.

A second interface asks a single question. Of n suppliers choose
the subset X and ask whether their live m-bit rows cover a demand Y.
Put X in the request and OR the **complement** of Y into the row
response. A conjunction of those m slots would now answer the
question. A separate receiver for each row is unnecessary. The
two-stage comparison is a deterministic conversation in which the
requester has X,Y and the rest of the network has the matrix. Can an
even more interactive ordinary binary conversation use fewer than
n+m bits? Allow all suppliers to pool their information for free.
Treat simultaneous electrical combination as a different model.

## The circuit works

Use the [rule compiler](../../scripts/collective/rules.py). A rule is
a list of earlier reads, a list of later writes, a sign, and a choice
of constant pulses or an ordinary TX word. Its Boolean meaning is

\[
 u_j=q_j \lor \bigvee_r
 \left(b_{rj} \land
   \left(\left(\bigwedge_{i\in I_r} u_i\right)
                  \mathbin{\mathrm{XOR}} \mathrm{invert}_r\right)\right).
\]

Here q is the request, I is the rule's read list, and b is its
output bitmap, zero outside its writes. Each right-hand side
depends only on earlier values. A second rule can consume the
result in the same frame. Negated conjunction already suffices
for arbitrary Boolean circuits given enough slots and rules.

Choose a period p ≥ 4. Data samples are at sⱼ = 338+p(j+1)−2
from START. The requester drives low on each true bit, then forces
low at sⱼ+1 regardless of data. The listener waits for its first
low at sⱼ plus the delay so far. Every successful on-time test
preserves the alignment. A miss advances to the recovery tick,
which stays aligned to every later recovery tick. The final delay
d is exactly zero for a satisfied conjunction and one otherwise.

A write of width w begins at sⱼ+d for a positive rule and
sⱼ+d−w for an inverted rule. Only one of these can cover sⱼ.
Neither can hit an adjacent sample because 1 ≤ w < p. The
compiler uses w=1 for a pulse, w=p−1 for an entire live TX body.
On a late positive burst, **every** sample sees a released
boundary. The payload can be all ones and still be invisible
at the samples. Off-center observers can see it.

[Rule](../../Pinwheel/Collective/Rule.lean) proves the delay
rule from greedy waits and the recovery tick, the width argument,
the result at every sample and a bound on the last contribution.
`extend` proves that appending rules with no output before slot n
preserves every earlier answer. The [construction](../../Pinwheel/Collective/RuleWire.lean)
also goes in the other direction. Solve the strictly causal
Boolean equations, then construct a wire satisfying all local
timing contracts. This proves existence, and uniqueness of the
sampled values, with a master providing the requests and recovery.
A translated output interval and the time of eligibility at each
test are hypotheses. This layer does not certify arbitrary Python
compilations against Ready. The pin cases test that step, including
every output drive before every edge.

### Limits of compilation

One chip per rule plus a requester. The requester streams a
trailing zero because the first RX bit is a dummy. Its first
64-bit admission therefore leaves at most 63 logical slots.
The code checks program space including halt, guard and pulse
durations, the time left for fetches, and consecutive live TX
destinations. It can turn an initial consecutive test block into
one guarded stream when the chip has no live TX. The synchronized
version first waits for low and then high so idle high alone
cannot start a computation. In the scripts listeners may start
arbitrarily early while the wire is idle and at most five clocks
after the requester. A sixth clock risks missing the marker.

The [product compiler](../../scripts/collective/products.py)
places one block of slots per vector. A matrix with n rows and
m columns takes n rules. A rule reads the slot of its own input
position and conditionally sends its m bits. The OR of all
selected rows is the Boolean product. Adjacent layers need two
unused slots at period four, none at five. For coverage add the
complement of the demand to the final vector on the master side
and test the entire block with one guard. One gap and one answer
slot follow the block. Dimensions d₀,…,dₗ cost

* 1+∑ᵢ₌₀…ₗ₋₁ dᵢ chips, plus one for coverage,
* ∑ᵢ dᵢ slots plus either 2l or zero gaps and two slots for
  optional coverage,
* ∑ᵢ₌₀…ₗ₋₁ dᵢdᵢ₊₁ local row bits plus the request and dummy.

The same program works for all rows and input vectors of those
dimensions if it compiles. [Portable tests](../../test/test_collective_rules.py)
include every 2×2 coverage instance, all 4,096 inputs to three
successive products of shapes 2×2, 2×2 and 2×1, and mixed signs,
bursts and fixed pulses. The [pin trials](../../scripts/collective/rule_pins.py)
check the complete transcript, including intermediate vectors.
Compiling a rule which reads slot 0 and sends in slot 2 at period
four fails for lack of an encodable gap. The compiler can reject
a schedule even when its Boolean expression is valid.

### The comparison changes with the baseline

In `rule-source-01/suppliers.json` the same 225 words on 33 chips
cover four different 31-by-30 instances. At five clocks per slot
the requester sends 64 bits and reads 64, including the dummy.
Thirty-one sources send 30 bits each. The answer sequence is
1, 0, 1, 1 after dropping a supplier, relaxing the demand and
replacing a live row. The scripts take 1,932 clocks per question
including the 274-clock start spread and host releases. Installation
takes up to 1,961 more. The complete run costs 662 commands and
318,267 chip edges. There are 930 local row bits per question,
but just 30 simultaneous row samples on D.

In a simultaneous query-blind upload every separate supplier
must distinguish all its possible rows. A singleton selection
and demand can probe any bit. For interaction, pool all suppliers
into one party for free. Sending the selection and receiving
the union takes n+m bits. [CoverProtocol](../../Pinwheel/Collective/CoverProtocol.lean)
proves both constructions and the simultaneous bound.
[CoverBound](../../Pinwheel/Collective/CoverBound.lean) proves
n+m necessary for n,m ≥ 2 even allowing arbitrary interaction and
the requester to use its own inputs when decoding. Differences
of response columns over GF(2) contain a triangular containment
matrix on all nonempty selection and demand pairs. Its size
(2ⁿ−1)(2ᵐ−1) exceeds the leaf capacity of n+m−1 bits.
This makes 61 logical bits an exact benchmark in the pooled model.
The circuit adds a gap and an explicit answer slot. Its appeal is
realizing the pooled computation with isolated suppliers and the
same interface. The [compatibility test](collective-compatibility.md)
goes further by letting both parties use the interaction at once.

The cold control with only a high wait emitted at 103 initially
and 352 on reuse. A one-clock late unsynchronized start changed
1111101 to 1101100. Removing the recovery sink changed 0001100
to 0001111. All three controls had successful host receipts.

```sh
lake --no-cache build Pinwheel.Collective.RuleWire Pinwheel.Collective.CoverProtocol
python3.12 -B -m unittest test.test_collective_rules
```
