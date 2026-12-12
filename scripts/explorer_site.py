"""Render the Pinwheel essay and experiments as offline HTML."""

import base64
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import posixpath
import re
from urllib.parse import unquote, urlsplit

import compact_execution
import streaming_ready_compile


ROOT = Path(__file__).resolve().parents[1]
EXPERIMENTS = {
    "OBSERVATION": "experiments/observation/index.html",
    "EQUIVALENCE": "experiments/extra-clock/index.html",
    "ARCHITECTURE": "experiments/architecture/index.html",
    "COMPOSITION": "experiments/composition/index.html",
}
GITHUB = "https://github.com/attilio-castano/pinwheel/blob/"
WEBSITE = "https://attilio-castano.github.io/pinwheel/"
PROOF = "Pinwheel/Hardware/Reactive/I2CReadTarget.lean"


def spi_transfers(session):
    transfers = []
    for transfer in session["transfers"]:
        frames = session["frames"][transfer["startFrame"]:transfer["completeFrame"]]
        transfers.append({
            "tx": transfer["txHex"].upper(), "rx": transfer["decodedRxHex"].upper(),
            "clock": [(f["state"]["levels"] >> 1) & 1 for f in frames],
            "out": [f["state"]["levels"] & 1 for f in frames],
            "reply": [f["rawInputs"] & 1 for f in frames],
        })
    if [len(t["clock"]) for t in transfers] != [260, 260, 102]:
        raise ValueError("Revisit the SPI diagram and its time scale for the new recording.")
    return transfers


def timing_rows(clocks):
    rows = []
    limits = clocks["window"]
    for name, label in (("baseline", "None"), ("late", "Before"), ("low", "After")):
        run = clocks["reads"][name]
        offset = run["sample"] - run["rise"]
        low = run["nextRise"] - run["sample"]
        fits = (limits["earliestSample"] <= offset <= limits["latestSample"] and low <= limits["lowLimit"])
        rows.append(f'<tr data-run="{name}" class="{"fit" if fits else "miss"}"><th scope="row">{label}</th>'
                    f'<td>0x{run["payload"]:02X}</td><td>{len(run["scl"])}</td><td>{offset}</td><td>{low}</td>'
                    f'<td>{"Pass" if fits else "Fail"}</td></tr>')
    return "\n".join(rows)


def memory_programs():
    """Run the paired prototype's actual layout algorithm at its capacity boundary."""
    action = compact_execution.Op(levels=1, enabled=1, duration=255)
    full = compact_execution.linear([action] * 31)
    if full.used_rows != compact_execution.ROWS or full.used_rows != 32:
        raise ValueError("Revisit the 31-action layout.")
    try:
        compact_execution.linear([action] * 32)
    except ValueError as error:
        if str(error) != "capacity: 33 successor rows exceed 32":
            raise
    else:
        raise ValueError("Revisit the 32-action counterexample.")
    return dict(capacity=compact_execution.ROWS, programs=[
        dict(actions=31, required=full.used_rows), dict(actions=32, required=33)])


def switch_programs():
    """These are the two uploads in ready_tx_fifo_replay.replay_protocol_reload."""
    i2c = streaming_ready_compile.i2c_image().words
    spi = streaming_ready_compile.spi_image(mode=0).words
    if (len(i2c), len(spi), streaming_ready_compile.I2C64_BITS) != (7, 4, 585):
        raise ValueError("Revisit the protocol handoff.")
    words = dict(i2c=[f"{word:064b}" for word in i2c], spi=[f"{word:064b}" for word in spi])
    rows = [f'<tr><th scope="row">{i}</th><td>{word:016X}</td><td>{(spi[i] if i < len(spi) else word):016X}</td></tr>'
            for i, word in enumerate(i2c)]
    return words, "\n".join(rows)


def placement():
    record = json.loads((ROOT / "physical/experiments/physical-target-results.json").read_text())
    variants = [record["variants"][name] for name in ("control", "paired")]
    saving = 100 * (1 - variants[1]["area_um2"] / variants[0]["area_um2"])
    if (record["status"] != "passed" or record["physical_stage"] != "OpenROAD.STAMidPNR-2"
            or round(saving, 6) != -record["comparison"]["area_delta_percent"]
            or [v["macro_count"] for v in variants] != [2, 1]):
        raise ValueError("Revisit the matched placement comparison.")
    rows = []
    for label, values in [
        ("SRAM", ["Two 64×64", "One 512×64"]),
        ("Flip-flops", [f'{v["state_flip_flops"]:,}' for v in variants]),
        ("Component area (µm²)", [f'{v["area_um2"]:,.0f}' for v in variants]),
        ("Setup margin (ns)", [f'{v["corners"]["nom_slow_1p08V_125C"]["setup_ns"]:.3f}' for v in variants]),
    ]:
        rows.append(f'<tr><th scope="row">{label}</th><td>{values[0]}</td><td>{values[1]}</td></tr>')
    return "\n".join(rows), f"{saving:.2f}"


class Links(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.ids = set()
        self.links = []
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            if attrs["id"] in self.ids:
                raise ValueError(f'Duplicate id: {attrs["id"]}')
            self.ids.add(attrs["id"])
        if tag == "a":
            self.links.append(attrs["href"])


def check_reference(revision, path, fragment, blob):
    """Resolve current links in the checkout and recorded links in their Git tree."""
    if revision == "main":
        source = ROOT / path
        if not source.is_file():
            raise ValueError(f"Missing repository reference: {path}")
        if not fragment:
            return
        contents = source.read_text()
    else:
        contents = blob(revision, path).decode()
    if not fragment:
        return
    lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
    if lines:
        first, last = int(lines[1]), int(lines[2] or lines[1])
        if 1 <= first <= last <= len(contents.splitlines()):
            return
    elif path.endswith(".md"):
        # The papers linked by the site use plain, unique ATX headings.
        headings = re.findall(r"^#{1,6} +(.+)$", contents, re.MULTILINE)
        if any(re.sub(r"[^\w -]", "", title.strip().lower()).replace(" ", "-") == fragment
               for title in headings):
            return
    raise ValueError(f"Missing repository target: {revision}/{path}#{fragment}")


def validate_links(pages, blob):
    """Check navigation in both directions between the site, its sources and READMEs."""
    documents = {name: Links(text) for name, text in pages.items()}
    for name, doc in documents.items():
        for href in doc.links:
            if href.startswith(GITHUB):
                link = urlsplit(href[len(GITHUB):])
                revision, source = unquote(link.path).split("/", 1)
                check_reference(revision, source, unquote(link.fragment), blob)
            elif not href.startswith("https://"):
                path, _, fragment = href.partition("#")
                target = posixpath.normpath(posixpath.join(posixpath.dirname(name), path)) if path else name
                if target not in documents or (fragment and fragment not in documents[target].ids):
                    raise ValueError(f"Broken link from {name}: {href}")
    for readme in (ROOT / "README.md", ROOT / "docs/README.md"):
        for href in re.findall(r"\]\(([^)]+)\)", readme.read_text()):
            if not href.startswith(WEBSITE):
                link = urlsplit(href)
                if not link.scheme:
                    source = readme.parent / unquote(link.path) if link.path else readme
                    check_reference("main", source.relative_to(ROOT).as_posix(), unquote(link.fragment), blob)
                continue
            path, _, fragment = href[len(WEBSITE):].partition("#")
            if not path or path.endswith("/"):
                path += "index.html"
            if path not in documents or (fragment and fragment not in documents[path].ids):
                raise ValueError(f"Broken website link in {readme.name}: {href}")


def render(directory, session, cases, clocks, blob):
    """Pages inline their own data, styles and scripts for file:// use."""
    shell = (directory / "page.template.html").read_text()
    css = (directory / "site.css").read_text()
    common = (directory / "site.js").read_text()
    revision = clocks["sourceRevision"]

    def page(name, title, description, payload, **values):
        essay = name == "essay"
        prefix = "" if essay else "../../"
        script = (directory / f"{name}.js").read_text()
        body = (directory / f"{name}.template.html").read_text()
        html = shell.replace("__BODY__", body)
        current = ' aria-current="page"'
        values.update(
            TITLE=escape(title), DESCRIPTION=escape(description),
            HOME=prefix + "index.html", **{key: prefix + path for key, path in EXPERIMENTS.items()},
            ESSAY_CURRENT=current if essay else "", EXPERIMENT_CURRENT="" if essay else current,
            REPO=GITHUB + "main", RECORDING=GITHUB + revision,
            STYLE=css + ("" if essay else (directory / "experiment.css").read_text())
                  + (directory / f"{name}.css").read_text(),
            SCRIPT=common + script,
            DATA=json.dumps(payload, separators=(",", ":"), allow_nan=False).replace("<", "\\u003c"),
        )
        return re.sub(r"__([A-Z_]+)__", lambda match: values[match[1]], html)

    def image(name, kind="webp"):
        raw = (directory / f"{name}.{kind}").read_bytes()
        mime = "svg+xml" if kind == "svg" else kind
        return f"data:image/{mime};base64," + base64.b64encode(raw).decode()

    area, saving = placement()
    words, word_rows = switch_programs()
    write = clocks["stop"]["revised"]
    proof = blob(revision, PROOF).decode().splitlines()[153:156]
    if len(proof) != 3 or not all(key in line for line, key in zip(proof, (
            "filterMap Observation.capture", "wireChanges registered", "registered.length = clocks + 1"))):
        raise ValueError("Revisit the read_completes excerpt.")
    pages = {
        "index.html": page("essay", "Pinwheel — Designing a chip and its specification together",
            "How two registers changed three protocols, and how a promise about one pulse shaped the memory of a programmable chip. An interactive essay on formal co-design.",
            dict(transfers=spi_transfers(session), cases=cases, sda=write["sda"][write["stop"] - 8:]),
            ROUTING=image("routing"), SAMPLERS=image("samplers"), UART=image("uart", "svg"), SAVING=saving),
        EXPERIMENTS["OBSERVATION"]: page("observation", "How old is a bit? · Pinwheel",
            "Change the age of a sample and see what happens to UART reception, SPI speed and the end of an I²C write.",
            dict(stop=clocks["stop"])),
        EXPERIMENTS["EQUIVALENCE"]: page("extra-clock", "When can you afford an extra clock? · Pinwheel",
            "Move a one-clock delay through three simulations of an I²C read, then compare two queues that agree on every public pin.",
            dict(reads=clocks["reads"], window=clocks["window"]),
            TIMING_ROWS=timing_rows(clocks),
            THEOREM=escape("\n".join(line.strip() for line in proof))),
        EXPERIMENTS["ARCHITECTURE"]: page("architecture", "Can memory keep up with a wire? · Pinwheel",
            "Fit a memory read inside one pulse, find the program that broke the layout and compare placed areas.",
            memory_programs(), AREA_ROWS=area, SAVING=saving),
        EXPERIMENTS["COMPOSITION"]: page("composition", "Can the next program start here? · Pinwheel",
            "Follow an I²C read, a shorter SPI upload and a stale start on one chip without a reset between programs.",
            words, WORD_ROWS=word_rows),
    }
    validate_links(pages, blob)
    return pages
