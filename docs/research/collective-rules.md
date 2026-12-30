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
