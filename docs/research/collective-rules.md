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
