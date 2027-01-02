# Program the pins

**What can one device say to another without asking a host to interpret
the reply?** Try a sensor clock that tells a second listener which gain
comes next. Then let the first gap in a train of pulses select another
operation. Finally try to make two honest listeners disagree.

To write code first, start with [Flow on one device or many](flow.md).
Three operations express both the serial programs and the timing
of a network. Try the examples in plain Python before installing
any tools for RTL or proof.

Open [the local laboratory](index.html) directly in a browser. Edit the
programs, follow the traces and copy a command from **Verify locally**.
The browser predicts. The command runs the actual RTL with simulated
peers. Add `--prove` for a local Lean check of the stated claims.

From the repository root, use Python 3.12 and `iverilog` and `vvp` on
`PATH`. An existing [tool installation](../development.md) can also
supply `PINWHEEL_TOOLS/oss-cad-suite/bin`. The optional proof needs
[the pinned Lean version](../../lean-toolchain) on `PATH` through
`lake`. No site build, CAD flow or gate netlist is required.

```sh
python3.12 -B scripts/demo-programs.py
```

## Three edits

| Try | What to inspect |
| --- | --- |
| **Speak** · `--speak`, then `--sensor B32 --low 4` | UART, I²C, SPI and JTAG run successively on one device. The first sensor read programs the next one. Look at both conversions. |
| **Cooperate** · `--repair 110001 111110 0010 --quiet` | Change the first mask to `110101`. The vacancy moves from job 2 to 4, crew 1 becomes crew 2 and yes becomes no. The only changed command data is one START bit, plus the frame checksum. |
| **Survive** · `--vote 0000111 --style simple --low 8 --fault 4 --wave 0000000001` | At +9 the faulty output can swing a split vote. Add `--late 7`. Now one receiver misses that same pulse and the honest decisions split. |

Use each row's flags with `python3.12 -B scripts/demo-programs.py`.
Mask bit zero is on the right. The voting command numbers people
1 through 7. Jobs, crews and physical ports in the source start at 0.

Two useful changes of scale

* `--clock B32 --reader three` listens on the sensor clock alone.
  A late edge can change a mode even if the sender succeeds.
* `--board 001000 --prove` runs **six transfers without a reset**.
  The same seven devices on two pulled-up wires try a general lookup,
  repair its timing and load a resident ballot. Swap the inputs on
  one device. The lookup still returns a plausible bit. Read its
  owner's status to find the failure. The ballots survive the swap.
  [Which connections matter?](../research/collective-two-wires.md)

## Write a fourth program

Two devices announce occupied radio channels in the range 0–3.
They can collide. Is 3 the **second** available channel? A device can
reserve the first spare just by announcing it with the other two.

```python
from collective.flow import Date, first_free, nets, probe
from collective.bench import observe

a, b = Date("a", 3), Date("b", 3)
primary = first_free(a, b)
backup = first_free(primary, a, b)
program = probe(backup, at=3)

job = program.load({"a": 2, "b": 0})
print(job.budget(), nets(job.wires))
reply = observe(job, prove=True)
print(reply["answer"] == 0)
```

Run [the example](../../examples/second_spare.py), which also checks
the answer by sorting the unused channels. Set `PYTHONPATH=scripts` for
your own file too. The result is active low.

```sh
PYTHONPATH=scripts python3.12 -B examples/second_spare.py 2 2
PYTHONPATH=scripts python3.12 -B examples/second_spare.py 2 0 --prove
```

| Occupied | First | Second | RX | Host change |
| --- | ---: | ---: | ---: | --- |
| 2, 2 | 0 | 1 | 1 | Baseline |
| 2, 0 | 1 | 3 | 0 | One local count goes from 3 to 1 |

`Date` names a private input and bounds its latest date. An integer
fixes a date. `first_free` returns the least missing nonnegative date.
Reuse a named expression to share it. Repeated announcements of the
same date cover it only once. `probe` compiles an equality test. It
fixes the images, placement and calendar before `load` binds any local
count. `observe` closes the wires in Icarus. You can compile, price
and inspect a program using `collective.flow` alone. The smaller
`collective.dates` import also works.

The [reservation theorem](../../Pinwheel/Collective/FlowDateMex.lean)
allows any number of repeated dates. If the first two spares are
`p` and `q`, then `p` is the **only** missing date below `q`. Here
the second gate hears all the first gate's sources and `p` itself.
Try `first_free(b, a, primary)`. The order makes no difference.
Omitting `a` can return a channel that is already occupied.
Only the equality bit goes into the reader's RX queue. The other
fields in the report help check the run afterwards.

A source announces date 0 at tick 260. Dates are spaced
12 ticks apart. A pulse lasts 17. A receiver waits for a released wire
and announces the gap five ticks later. Each stage adds ten ticks to
the origin, even when its search overlaps its predecessor's. Two
outputs on each source let its date reach both searches at the right
times. The second search feeds the probe.

Read `nets(job.wires)` as a wiring list. Each pair is (chip, pad).
Join one row at a time. The output pads in different rows must be
disjoint. Attach a pull-up to each line and tie unused inputs high.

| Output pads joined | Input pad | Role |
| --- | --- | --- |
| (0, 0) and (1, 0) | (2, 0) | Find the first gap |
| (0, 1), (1, 1) and (2, 0) | (3, 0) | Find the next gap |
| (3, 0) | (4, 0) | Sample the result |

These are logical connections. [The wiring check](../research/collective-review.md#a-wiring-check-before-simulation)
covers passive connectivity. Actual loading and timing need separate
validation. To simulate one tick on every path, pass
`delays=dict.fromkeys(program.schedule.edges, 1)` to `load`.

| What the five chips cost | Value |
| --- | --- |
| Wiring | Three pulled-up signal nets plus shared clock, reset and five concurrent quad host ports |
| Cold load | 23 instruction words, five commits |
| Whole transfer including upload and release | 40 commands, 9,806 active port clocks in total, 2,792 elapsed clocks |
| Relative to the start of START framing | Acceptance at 90, no host traffic on [245,335), raw probe sample at 327 |
| Host payload during execution | Zero TX bits, one RX bit, no intermediate read |

An ordinary host that already knows both channels should just sort
them. This exercise shows how to use a result **on the wires**.
The network exposes activity and timing. It offers no secrecy.

### Change the question

For a small table, describe examples instead of gates.

```python
from collective.flow import Date, Specification, probe

rule = Specification((Date("x", 2),), (((1,), 1), ((2,), 0)))
assert rule.minimum() == 1
program = probe(rule.compile(), at=1)
```

At date zero, inputs 1 and 2 still look identical. Returning 0 on
just one of them is impossible then. `compile(0)` rejects it.
`compile()` shifts **both** outputs one date later. The probe now
recognizes input 2. Omitted rows have no specified result. The
[completeness theorem](../research/collective-dates.md#a-complete-language-of-dates)
concerns the abstract date language. Device count, counter capacity,
pulse widths and delay bounds still constrain physical lowering.

### Inspect a run

Each command prints a new directory under `build/collective/`.
Open `Check.lean` to see the exact statement. In the spare example it
[connects](../../Pinwheel/Collective/ReplayDates.lean) the installed
words and local counts to the gate equations,
pin histories and unique sampled-ready execution from accepted START
through the read deadline. Serial upload and external readout have
separate digital checks. Rerun the command after editing. The proof
applies to that instance. Read its scope before drawing a more general
conclusion.

```sh
python3.12 -B -m unittest discover -s test -p 'test_collective_dates.py'
python3.12 -B scripts/check-dates.py --tag dates-01 --prove
```

Choose a fresh tag each time. The second command needs the Lean
toolchain even without `--prove`. It compares the executable model
and RTL on 36 runs. The flag also checks the quoted executions in
the kernel. The checks include a changed pin reading that leaves
the isolated chips' answers intact but fails the wiring equation.

One run tries a wire one tick too late. With both inputs zero and one
tick on each internal tap, four ticks on the last wire are safe. Five
can make the reader claim equality with channel 3 when the second spare is 2. Both
transactions complete. The public `load` refuses the latter timing.
Only the negative test bypasses that check.

For the assumptions behind each demonstration see
[the experiments](../research/collective-showcase.md). For the
mathematics, comparison baselines, replay instructions and known
limits see [the review guide](../research/collective-review.md).
