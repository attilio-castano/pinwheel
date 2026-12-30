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
