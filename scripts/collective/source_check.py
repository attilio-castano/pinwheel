"""Quote the editable Flow source itself for independent Lean readback."""
import json

from streaming_ready_compile import validate_image

from .checks import require
from .contacts import Hold, Wait
from .demo_checks import words


def some(value, show=str):
    return "none" if value is None else f"(some {show(value)})"


def pair(values):
    return f"({json.dumps(values[0])}, {json.dumps(values[1])})"


def step(s):
    if isinstance(s, Hold):
        return f".hold {s.ticks} {json.dumps(s.drive)} {some(s.change, pair)}"
    if isinstance(s, Wait):
        return f".wait {json.dumps(s.pattern)} {json.dumps(s.drive)} {some(s.within)}"
    return (f".every {{ period := {s.period}, atTick := {s.at}, pins := {pair(s.drive)}, "
            f"sample := {some(s.sample)}, send := {some(s.send)}, "
            f"drain := {json.dumps(s.drain)}, invert := {json.dumps(s.invert)}, "
            f"test := {some(s.until, json.dumps)}, within := {some(s.within)}, "
            f"last := {some(s.last, pair)} }}")


def quote(script):
    """Use original times, pin strings and optional fields, before any splitting."""
    script.compile()  # validate the literal domain before printing it
    steps = ",\n      ".join(map(step, script.steps))
    return f"⟨[{steps}], {json.dumps(script.idle)}, {json.dumps(script.fault)}⟩"


def claim(programs):
    """Allow the measured image and quoted source to have independent origins."""
    lines = ["import Pinwheel.Collective.FlowReadback", "open Pinwheel.Collective.Flow.Source"]
    for i, (script, image) in enumerate(programs):
        validate_image(image)
        pins = f"⟨{image.idle_levels}, {image.idle_enabled}⟩"
        lines.append(f"""
def source{i} : Script := {quote(script)}

example : (source{i}.read {words(image.words)} {pins}).isSome = true := by decide +kernel""")
    return "\n".join(lines)


def uploads(scripts, observed):
    """Bind a peripheral driver's word lists to the editable recipes."""
    programs = []
    for script, actual in zip(scripts, observed, strict=True):
        image = script.compile()
        require(image.words == tuple(actual), "Uploaded words differ from the Flow program")
        programs.append((script, image))
    return claim(programs)
