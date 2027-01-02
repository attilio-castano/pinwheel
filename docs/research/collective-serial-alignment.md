# One text goes in and all prefix scores come back

## Question and test

At `25717a51`, [ordered matching](collective-alignment.md)
takes one or more sources of arbitrary compatibility bits
per row. For a fixed binary pattern of m letters and text of
n letters, can we remove **all** matrix senders? Try one
duplex stream for the entire array and three non-transmitting
guards per pattern letter. Aim for one new optimum per text
bit after pipeline fill. Keep the program images, lengths,
host frames and timing independent of the text content.
Allow a change in wiring for a new pattern. No new engine.

Let t₀=340. Transmit at period eight as before. Pin 1
provides a common strobe at t₀+8j+4. Send each text bit
in agreement polarity with the first pattern bit. An
alternative is to add one fixed retiming stage at the head
and let the first wire choose the initial polarity. Count
all bits including any padding. For row i and column j,
indexed from zero, put T=t₀+8(i+1+j).

* Try one additional guard D per row. It tests the common
  strobe and a data input, both high. Give it stride **seven**,
  low duration four and high one. Sink output 0 during
  waiting and high, and output 1 during low and boundary.
  Predict complementary outputs while active. Test at T−4.
  A match should release pin 0 at T through T+4, with a
  mandatory low at T+5. A miss should keep pin 0 low.
  At T+4 the next D can take either pin. Wire pin 0 if the
  pattern letter stays the same, pin 1 if it changes.
* Feed D's pin 0 to a worker W with data sense low and
  incoming vertical sense high. This should implement the
  usual two contacts at 0 and 5. Use the existing relay R
  with the common strobe. It should produce, on pin 0, the
  complemented rise of the prefix LCS length. Fan out to
  the next worker and return the bottom relay to RX on the
  one source. Expect bit m+1+j in RX to report column j.
* Test a public TX length N=n+2m+1. Use at least N+1
  contacts on each D, n+1 on W and R. Try arbitrary text
  padding. After n columns W, R have at most i+1, i+2
  credits left. Appending arbitrary bits should still
  consume all credits by the last strobe. When a W or R
  finishes, it leaves the line high. D stays active for
  the padded data. Once TX stops, its two outputs release.
  Check whether all D then finish in linear total time
  even on opposite pattern changes. Prove the worst-case
  costs or show where this breaks.

Keep the [local resource limits](collective-protocols.md#initial-allocation).
Start with mathematical analysis and a pulse oracle, then
a simultaneous Lean execution under fresh attempt names
with up to two million source chip edges in the first
series. Reserve RTL and frozen functional gates for cases
declared here after checking the source. Charge all devices,
wires, preloaded residue, scripts, total frame and host
traffic, including the leading and trailing invalid samples.
Compare with computing an ordinary LCS on the two strings,
and with the arbitrary matrix route for fixed alphabet
inputs. The purpose is to find out what can be computed
*on the links* using just the original wait and stream
primitives. Seek useful extensions, counterexamples to
fragile encodings, and an honest account of the cost.

### First source comparison

[Systolic arrays for LCS](https://www.sciencedirect.com/science/article/abs/pii/S0167926098000030)
are an established idea. Here the design question is whether
ordinary wait instructions plus the sampled state of the
wires can implement such an array. See also the earlier
[comparator construction](collective-alignment.md#context).
We do not assert priority or speed over specialized logic.

The first pulse sweep passed 5,580 texts, patterns and pads
through m=4, n=5. Eight [bank scripts](../../scripts/collective/serial_alignment_pins.py)
then passed at the source level. For multiple texts, send
each in agreement polarity with the first pattern letter.
The joint text has that letter if all providers agree on it,
and the other letter otherwise. Tie only their data pins.
Use one common strobe and return the same bottom pulse to all.

Replay `serial_lcs` and `serial_long`, eight cases, 867,562
chip edges per model. Use the same one-runner and four-process
limits as the matrix comparison and a ceiling of 900,000
chip edges per model on RTL and guard-03 functional gates.
Check all source identities and complete wire traces. Require
the following outcomes including the wrong tap.

* 010010 against 110001100 gives five. Changing all the
  padding keeps the score surface over the text. Exchanging
  the predecessor tap of row 2 complements the pattern
  suffix and gives four, with identical host messages.
* Eight ones against 64 identical symbols gives zero or
  eight. Check an alternating match over 42 letters too.
* The three suppliers in `serial-joint` should each
  receive all 16 rises on the combined wire, despite their
  separate scores of 12, 10 and 10.
* Use one source and 24 guards on the 1,024-letter text.
  The last bit must raise the optimum to eight. Distinguish
  the raw sample at tick 8,597 from the last completion
  at 15,868 and the cold session length of 17,076 ticks.

## Digital result

`serial-01` at `a3f433a0` passed all eight cases at the
source, RTL and frozen functional gates. The timing
predictions, including the final retimer fetch on which
pin 1 still sinks, agreed at every sampled clock. This
includes the joint text and the tap swap. The tap swap
changes a valid pattern into a different valid pattern.
There is no on-wire way in this test to tell which was
intended.

| Case | Sources | Guards | Symbols per TX | Final sample | Last completion | Cold to all released |
|---|---:|---:|---:|---:|---:|---:|
| Six letters, nine text bits | 1 | 18 | 22 | 461 | 645 | 1,970 |
| Change one tap | 1 | 18 | 22 | 461 | 652 | 1,970 |
| All matches | 1 | 24 | 81 | 917 | 1,137 | 2,676 |
| No matches | 1 | 24 | 81 | 917 | 1,585 | 2,676 |
| Joint text | 3 | 48 | 49 | 597 | 1,036 | 2,332 |
| Long text | 1 | 24 | 1,041 | 8,597 | 15,868 | 17,076 |

The first two times are clock indices from the end of
cold installation. The last is the total clock count,
including the 736 parallel boot clocks. In the long case
we check 8,192 potential pairs. Only 1,041 bits of TX
payload enter, including 17 overhead bits. The final
score increases at columns 1, 2, 3, 4, 1,020, 1,022,
1,023 and 1,024. The sender's RX sample at index m+1+j
is low exactly at a rise in column j (zero-based). RX
export is chunked. Sampling time is earlier than delivery
of the last packet to the host.

For eight rows the arbitrary-matrix version would send
8 × 1,025 = 8,200 bits on eight parallel sources plus 16
guards. The serial version uses 25 devices, a common strobe,
one data feed, one return and independent host ports. It
uses 160 packets including installation and release. Each
TX-backed dimension of the problem has shrunk to the raw
text plus a short tail. This saves input traffic when all
rows compare against the same text. It does not make an
ordinary CPU send a matrix to compute an LCS. A single
controller already holding the pattern can work on the
text directly. The point is that a reusable comparison
array, including its state, fits in these I/O operations.
