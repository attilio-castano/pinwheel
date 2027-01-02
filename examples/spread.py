"""Do three local 3-bit readings fit in any band of the requested width?

    PYTHONPATH=scripts python3.12 -B examples/spread.py 3 4 3 --width 1
"""
import argparse

from collective.flow import Every, Hold, Script, Site, Wait, fabric


def spread(width=0):
    if type(width) is not int or not 0 <= width <= 7:
        raise ValueError("Choose a width from 0 to 7")
    # Three ticks per unit. Send for the entire seven-unit range.
    stamp = Script(Every(3, at=1), Hold(21, "0"))
    source = Site(stamp, outputs=("bus",))
    # Allow one tick per tap. The latest possible first low is +25.
    # Wait consumes two ticks from that raw edge.
    after = 21 + 3*width + 1
    read = Script(Wait("0", within=26), Every(after, at=after-2, sample=0))
    return fabric(a=source, b=source, c=source, reader=Site(read, inputs=("bus",)))


def main():
    from collective.bench import observe

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=int, choices=range(8), nargs=3)
    parser.add_argument("--width", type=int, default=0, choices=range(8))
    parser.add_argument("--prove", action="store_true")
    args = parser.parse_args()
    program = spread(args.width)
    a, b, c = args.data
    job = program.load(dict(a=a, b=b, c=c, reader=1))
    print(job.budget())
    result = observe(job, prove=args.prove)
    print(result)
    expected = max(args.data)-min(args.data) <= args.width
    if result["rx"]["reader"] != str(int(expected)):
        raise RuntimeError("The wire and local reference disagree")


if __name__ == "__main__":
    main()
