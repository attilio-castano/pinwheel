"""Ask whether channel 3 is the second spare. See docs/programmability/README.md.

    PYTHONPATH=scripts python3.12 -B examples/second_spare.py 2 0 --prove
"""
from collective.dates import Date, Timing, first_free, probe


def radio(*, clock=Timing()):
    a, b = Date("a", 3), Date("b", 3)
    primary = first_free(a, b)
    backup = first_free(primary, a, b)
    return probe(backup, at=3, clock=clock)


if __name__ == "__main__":
    import argparse
    from collective.bench import observe

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b"):
        parser.add_argument(name, type=int, choices=range(4))
    parser.add_argument("--prove", action="store_true")
    args = parser.parse_args()

    program = radio()
    job = program.load({"a": args.a, "b": args.b})
    print("Budget", job.budget())
    row = observe(job, prove=args.prove)
    print("RX", row["answer"], "→", "yes" if row["answer"] == 0 else "no")

    # These are checks after execution. Only the final equality bit went to RX.
    unused = sorted(set(range(4)) - {args.a, args.b})
    if (row["answer"] == 0) != (unused[1] == 3):
        raise RuntimeError("Disagrees with the second unused channel")
    print("Reference spares", unused[:2], "· observed pulse starts", row["starts"])
