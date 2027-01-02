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
