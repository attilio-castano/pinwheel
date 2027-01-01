# Can all four timing states be read at once?

The [adapter](collective-language.md#the-price-of-an-adapter)
criterion works for direct registers. For more
general interfaces we know [how to separate two
local phases](collective-language.md#the-first-contact-and-the-missing-state).
The questions can interfere. One experiment may
eliminate a distinction needed by the next.

## The price to test

Start with n arbitrary source phases. Permit two
fresh sites per source plus a ready pilot. A fresh
site has no private knowledge of its source.
Permit fixed code only. The public A and B votes
are the only path between sites. Try to finish
in 2n+3 split slots, with direct outputs determining
**every** entering phase up to the necessary
identification of 6 with 7. Count the pilot, every
receiver and every reserved credit. No claim that
these prices are optimal. Compare two bits per input
as a width bound and test the smaller input alphabet
of a caller that only promises the three holds.

Try these instructions. The pilot offers A until
the exceptional slot. In each sweep, cell i offers
B at its own index only.

1. On the first sweep, record B on copy one.
   Release B on an A pulse addressed to copy one.
   That copy should be ready iff the source was
   ready. Old B holds now enter the electorate.
2. On the second sweep both copies listen to B.
   The first copy can only do this if previously
   released. The second should record whether the
   source **can now vote**.
3. Send B without A or an A marker. Let nobody
   listen. Test what happens to original A holds
   at 4 versus 5. Use an A pulse against the data
   while B clears to read the result of all three
   tests together.

Check this in Lean for arbitrary width. Prove what
then follows for an arbitrary fixed continuation.
Separate exact phases from the three-hold stage
interface. Price the same experiment with no offered
pulse at A in the first sweep. Try removing an
observation or moving a release. Use the existing
[comparison contract](collective-language.md#comparison-contract).
No extra connected runs planned here.
