# One language from a pin to a fabric

This is the integration study for [one review](collective-review.md).
Keep the chip, assembler, independent protocol drivers and release
tests fixed. Ask whether the programs already in use can share
a source language. Use *exact* firmware equality as a control,
including idle pins and otherwise invisible phase splits.

## Test of the abstraction

Start a local clock at START acceptance. Separate a question on a
fixed raw edge from a question that waits for its first true edge.
After a match the remaining calendar moves with it. A new output
can supply the very next question, even on another chip.

* Reproduce the UART, SPI, I²C, JTAG and HX711 images and the
  transmit-only Ethernet timing example. Compare to the independent
  implementations, including limits, START counts and negative cases.
* Put the same operations underneath the date compiler, the repair
  election and the two-wire vote. Preserve the proofs and adverse
  timings. A pulse used as a shared answer must have a legal wiring
  and satisfy every reader's timing window.
* Give a programmer a way to inspect and change the schedule before
  involving the testbench. Check actual raw edges, output pins and
  retention against the existing digital peers and replay tools.
  Keep assumptions about queue service and external wires explicit.

## Local validation plan

Use fresh names under `build/validation/` in the development checkout
for small host tests and kernel checks. Leave the inventoried
`build/collective/` tree alone. Use independent clean local checkouts
for end-to-end runs. Keep receipts with the [review](collective-review.md).

Bound each new connected example to one million chip clocks per
backend, ten minutes per run and at most four concurrent simulators.
Use one Lean worker for development checks up to ten minutes each.
The [existing proof and hardware regressions](../validation.md)
and earlier [review plan](collective-review.md) retain their own
bounds. Run expensive suites in succession and stop on unexplained
disagreement. No new physical run or external publication is involved.
