"""Render the Pinwheel essay and experiments as offline HTML."""

import base64
from html import escape
from html.parser import HTMLParser
from itertools import zip_longest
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
ROUTES = {"HOME": "index.html", "EXPERIMENTS": "experiments/index.html", "EVIDENCE": "evidence/index.html",
          **EXPERIMENTS}
GITHUB = "https://github.com/attilio-castano/pinwheel/blob/"
WEBSITE = "https://attilio-castano.github.io/pinwheel/"
PROOF = "Pinwheel/Hardware/Reactive/I2CReadTarget.lean"
# The parent and the revision that changed how the I²C write finishes.
BEFORE_STOP = "95da15ef1e844ad703e212588f6db03144989d95"
AFTER_STOP = "a256e7847dc3230f90a62cc9e4e9c797e8cd9108"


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
    def pins(run):
        return zip(run["scl"], run["sda"], strict=True)

    rows = []
    limits = clocks["window"]
    original = clocks["reads"]["baseline"]
    for name, label in (("baseline", "Original"), ("late", "A"), ("low", "B")):
        run = clocks["reads"][name]
        offset = run["sample"] - run["rise"]
        low = run["nextRise"] - run["sample"]
        fits = (run["payload"] == original["payload"] and
                limits["earliestSample"] <= offset <= limits["latestSample"] and low <= limits["lowLimit"])
        comparison = zip_longest(pins(original), pins(run))
        difference = next((t for t, (a, b) in enumerate(comparison) if a != b), "—")
        bits = "".join(f'<span>{bit}</span>' for bit in f'{run["payload"]:08b}')
        rows.append(f'<tr data-run="{name}" class="{"fit" if fits else "miss"}"><th scope="row">{label}</th>'
                    f'<td class="bits" aria-hidden="true">{bits}</td>'
                    f'<td>0x{run["payload"]:02X}</td>'
                    f'<td class="limits">{offset}</td><td class="limits">{low}</td>'
                    f'<td class="exact">{len(run["scl"])}</td><td class="exact">{difference}</td>'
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


def session_figure():
    """Plot successive intervals, including host service, from the release replay."""
    study = ROOT / "docs/research/streaming-8x4-jane-street-behavior-20261115.md"
    runs = re.findall(r"^\| (\d+) \| (\w+) [^|]+\| [^|]+\| ([\d,]+) \|$", study.read_text(), re.M)
    labels = ["One byte", "64 bytes", "64 bits each way", "65 bits"]
    if [(n, protocol) for n, protocol, _ in runs] != [("1", "UART"), ("2", "I²C"), ("3", "SPI"), ("4", "JTAG")]:
        raise ValueError("Revisit the four-program session.")
    ends = [int(t.replace(",", "")) for _, _, t in runs]
    if ends[-1] != 22323 or ends != sorted(set(ends)):
        raise ValueError("Revisit the four-program time scale.")
    strip, steps = [], []
    start = 0
    for (_, protocol, _), end, label in zip(runs, ends, labels, strict=True):
        strip.append(f'<span style="flex:{end - start}">{protocol}</span>')
        steps.append(f'<li><b>{protocol}</b>{label}<small>Edge {end:,}</small></li>')
        start = end
    return "".join(strip), "".join(steps)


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
        ("Memory bits", [f"{2 * 64 * 64:,}", f"{512 * 64:,}"]),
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

    pages = {}

    def page(key, title, description, payload=None, **values):
        path = ROUTES[key]
        name = "essay" if key == "HOME" else Path(path).parent.name
        experiment = key in EXPERIMENTS
        directory_page = key in ("EXPERIMENTS", "EVIDENCE")
        style = css
        if experiment:
            style += (directory / "experiment.css").read_text()
        elif directory_page:
            style += (directory / "directory.css").read_text()
        body = (directory / f"{name}.template.html").read_text()
        current = ' aria-current="page"'
        experiments_current = current if key == "EXPERIMENTS" else ""
        if experiment:
            experiments_current = ' aria-current="location"'
        values.update({label: posixpath.relpath(dest, posixpath.dirname(path) or ".")
                       for label, dest in ROUTES.items()})
        values.update(
            TITLE=escape(title), DESCRIPTION=escape(description),
            ESSAY_CURRENT=current if key == "HOME" else "",
            EXPERIMENT_CURRENT=experiments_current,
            EVIDENCE_CURRENT=current if key == "EVIDENCE" else "",
            REPO=GITHUB + "main", RECORDING=GITHUB + revision,
            STYLE=style + (directory / f"{name}.css").read_text(),
            FALLBACK="", SCRIPTS="",
        )
        if payload is not None:
            encoded = json.dumps(payload, separators=(",", ":"), allow_nan=False).replace("<", "\\u003c")
            script = common + (directory / f"{name}.js").read_text()
            values.update(
                FALLBACK="<noscript>The text and results are available below. Enable JavaScript to change the figures.</noscript>",
                SCRIPTS=f'<script id="page-data" type="application/json">{encoded}</script>\n<script>\n{script}</script>',
            )
        html = shell.replace("__BODY__", body)
        pages[path] = re.sub(r"__([A-Z_]+)__", lambda match: values[match[1]], html)

    def image(name, kind="webp"):
        raw = (directory / f"{name}.{kind}").read_bytes()
        mime = "svg+xml" if kind == "svg" else kind
        return f"data:image/{mime};base64," + base64.b64encode(raw).decode()

    area, saving = placement()
    words, word_rows = switch_programs()
    strip, steps = session_figure()
    write = clocks["stop"]["revised"]
    proof = blob(revision, PROOF).decode().splitlines()[153:156]
    if len(proof) != 3 or not all(key in line for line, key in zip(proof, (
            "filterMap Observation.capture", "wireChanges registered", "registered.length = clocks + 1"))):
        raise ValueError("Revisit the read_completes excerpt.")
    page("HOME", "Pinwheel — Designing a chip and its specification together",
         "Pinwheel saw a high wire as low during a write and a read. Why did only one rule need to change? An interactive essay on formal co-design in Lean.",
         dict(cases=cases, sda=write["sda"][write["stop"] - 8:]),
         ROUTING=image("routing"), SAMPLERS=image("samplers"), UART=image("uart", "svg"),
         RUN_STRIP=strip, RUN_STEPS=steps)
    page("EXPERIMENTS", "Experiments · Pinwheel",
         "Change a delay, a reply, a memory layout or a program. Which differences can Pinwheel detect? Which can a device at its pins detect?")
    page("OBSERVATION", "Which error disappears? · Pinwheel",
         "Two input registers, two errors. Remove one register, adjust the SPI clock and look for a signal that separates two I²C rules.",
         dict(stop=clocks["stop"], transfers=spi_transfers(session)))
    page("EQUIVALENCE", "What can a replay hide? · Pinwheel",
         "Let two circuits hear a recorded reply, then let a device respond to each. Find out when a proof can travel from one circuit to another.",
         dict(reads=clocks["reads"], window=clocks["window"]), TIMING_ROWS=timing_rows(clocks),
         THEOREM=escape("\n".join(line.strip() for line in proof)))
    page("ARCHITECTURE", "Will 32 steps fit in 32 rows? · Pinwheel",
         "Try a program the first compiler rejected. Move one instruction into a register, then compare the measured area and timing of two designs.",
         memory_programs(), AREA_ROWS=area, SAVING=saving)
    page("COMPOSITION", "What can the chip forget? · Pinwheel",
         "Three old instructions and nine unread samples. Try to switch from I²C to SPI without resetting Pinwheel and see which state matters.",
         words, WORD_ROWS=word_rows)
    write_proof = "Pinwheel/Compile/I2CProofs.lean"
    if blob(BEFORE_STOP, write_proof) != blob(AFTER_STOP, write_proof):
        raise ValueError("Revisit the claim about the unchanged I²C compiler proof file.")
    page("EVIDENCE", "Technical evidence · Pinwheel",
         "Twelve clock rises, eleven samples. Follow one I²C read through Lean proofs, gate simulations and the timing assumptions in Pinwheel’s layout.",
         BEFORE_STOP=GITHUB + BEFORE_STOP, AFTER_STOP=GITHUB + AFTER_STOP, SAVING=saving)
    validate_links(pages, blob)
    return pages
