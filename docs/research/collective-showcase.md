# Provable programmability

## The demonstration to build

The competition chip stays fixed. The programs,
data and connections are the experiment. Can a
visitor edit a program, follow an edge from the
circuit to the answer and find out which claims
are actually checked? Use a short route with
working examples, no hosted service, no change to
the entry or the candidate. All work stays on
`codex/collective-protocols` for review.

1. **Speak.** Keep the [entry's one-device
   sequence](../jane-street-8x4-entry.md#try-the-examples).
   Change a sensor read. Look for a second read
   that can expose a mistake the first one hides.
2. **Cooperate.** Follow a [date](collective-dates.md)
   into a [job and a repair crew](collective-return.md).
   Charge each upload, each kind of wire and all
   continuing service. Include at least one
   wrong answer due to timing. Distinguish an idle
   host from one running an unchanging schedule.
3. **Survive.** Answer the seven-device question at
   the end of `main:docs/pinwheel-fabrics.md`
   (local main `6d0c2b3b`). Start from the suggested
   two banks of three and four. Attempt to break
   it before trusting it. The common clock,
   simultaneous launch and digital pull-ups are
   part of the question. Account for the actual
   guard sample, a fault's changing actions on
   every clock, the last honest decision and what
   a reader can learn after that deadline.

One fault may independently sink or release each
of its own connected outputs on any clock. There
is no driving high, clock interference or change
of connections. Each honest chip knows only its
own bit and program. There must be a common
decision including on split votes, and unanimity
of honest proposals must force that bit. After
launch there is no host service, external voter
or trusted participant. A later read may inspect
the result. It may not choose it. Keep this
specification distinct from either two times on
a shared wire or the earlier quorum certificates.

Preserve prior research and controls. Start after
the [current verification](collective-dates.md#comparison-to-finish-the-first-free-tests).
Use the [existing local limits](collective-language.md#comparison-contract).
Retain fresh attempts. Separate mathematical
proofs, executed checks on digital models and
the physical assumptions needed on a board.
Record further comparison decisions here.

## Seven-device comparison

Use one output per participant on its own bank,
A into input 0 and B into input 1 on everyone.
Disconnect all other outputs from voting.
Give honest devices two words, START count 1,
no TX or RX and idle released. First test eight
LOW clocks and drive through HIGH as proposed.
Check the unrestricted clock-by-clock fault by
proof and all seven choices of fault, 64 honest
assignments and both sampled actions by enumeration.
Include 128 good runs. Require the same logical
predicate as the corresponding Flow slot. Try
a second contact time on a single wire, a
participant on both nets, a singleton bank,
a fault that acts only for one clock, a
displaced sample and a longer guard budget.
Ask whether feedback makes one shared line
sufficient, or an always successful status plus
RX on one pin sufficient on these two banks.
Try to expose success on a disconnected probe
with the existing rows. Charge any change.

Use Ready execution and proofs about observations
under the ideal wiring. Treat transport separately.
For the first comparison use one proof thread,
Std only and up to 10,000 short digital traces
of at most 2,500 ticks for logic and Python
checks. Keep local evidence under fresh
`build/collective/show-*` attempts. Define pin
replays after deriving the deadlines. Require
a fixed decision with idle host pins after the
START request. A later inspection must validate
the transfer tag and distinguish a protocol
error from an accepted read of a timeout.
No change to the candidate. Use the judging
[guidance](https://blog.janestreet.com/protocol-emulator-asic-competition/)
on flexibility and evidence to keep an edit
and its explanation on the short path.

## A decision in two words

Call the START acceptance edge zero. Read state
just **before** each numbered edge. Program
the ballot as [one guarded stream](../../Pinwheel/Collective/SevenWord.lean)
and HALT. On output 0 a yes sinks in both
phases. A no releases. The guard tests both
bits for zero exactly once. The assembler
budget is 1. Lean uses the predecessor 0 in
`.misses 0`. The HOLD on the bank depends on
the proposal alone up to and including the
common sample.

| Edge | Eight LOW clocks | With L LOW clocks |
| --- | ---: | ---: |
| Begin driving | 2 | 2 |
| Sample physical inputs | 9 | L + 1 |
| Test the second sampler | 11 | L + 3 |
| No retained | 12 | L + 4 |
| Yes returns to LOW | 13 | L + 5 |
| Yes retained | 14 | L + 6 |

So L = 1 works with ideal wires. L = 8 allows
up to seven ticks to propagate a stable honest
proposal. The adversary can change at every
edge. It still needs a **common observation**.
An equal late observation of one earlier faulty
bit can be treated as the adversary's choice.
Different arrivals at honest receivers are a
different problem.

[Start.record](../../Pinwheel/Collective/SevenRecord.lean)
covers every permitted L and arbitrary raw inputs
from an accepted START through the deadline and
until inspection, assuming runtime and no RELEASE.
`Local.read` connects the phase to the Ready
engine status. No is FAULT. Yes is COMPLETED.
Both are retained, nonbusy and idle. Only the
former kept pc 0 and one remaining cell.
No requires a normal, accepted status response
from this program. A CRC error, a rejected
command or absence of a response never means no.

**A private witness for free in instruction
space.** Also sink output 1 during LOW. HIGH
begins regardless of success, so using it to
indicate yes would lie. Instead, the transition
back to LOW just before fetching HALT emits
one more tick on a yes. The timeout goes
straight to idle. This costs one optional
probe pad per device, zero rows or cycles.
`Start.probe` proves the distinguishing sample.
Disconnect these pads from both buses.
Local `show-proof-01..02` including the four
literal images and the HALT word. Only the
standard axioms. Transport, interconnection
and propagation are separate checks.

## Close the two wires

Start with [Election.solve](../../Pinwheel/Collective/SevenClosed.lean).
The whole environment is the seven bits, the optional
fault location and its arbitrary sequence of
sink/release actions, plus the choice of timing
and probes. The construction feeds the two wires
back into seven actual Ready step functions,
starting from free engines with the image in
place, generation 1 and START count 1. All later
engine commands are idle. Each tick uses a single
pre-edge snapshot. The dummy state of a faulty
engine is ignored. With eight LOW clocks, **only
action 9 can matter**. From 14 onward all honest
devices store the same result, including on split
votes. The theorem assumes no program loading,
host frontend or electrical model in its loop.
There is a proof of the premises, including the
feedback law, for this whole construction.

The [network theorem](../../Pinwheel/Collective/SevenNetwork.lean)
is more general. It allows any Ready queue depth,
any start edge, and separately delayed honest taps,
including the device's own. A pre-edge sample
from the allowed interval can only see the
proposal. The effective faulty bit still has to
be common. Agreement follows from common input
and identical guard logic. Sending different
proposals, marking different local probes and
inspecting at different times are all fine.

[Criterion](../../Pinwheel/Collective/SevenSplit.lean)
gives the exact condition **for this particular
predicate and direct drives**. Each bank needs
an honest driver, and some bank must be entirely
honest. For necessity try unanimous yes with
all bad drivers released, then unanimous no
with every bad driver sinking. These two tests
also suffice. Thus the 3 + 4 wiring even tolerates
any two faults confined to one bank. One on
each bank can force yes. The construction does
not count votes. Two yeses in opposite banks
beat five noes, four yeses in bank B alone lose.

Local `show-proof-03..05`. Ready model, standard
axioms. No statement here about a desynchronized
receiver, a high driver or a miswired pad.
