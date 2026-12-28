"""Run the December TTIHP27a precheck on a pinned set of Pinwheel views.

The archived November runner retains its original defaults. This adapter
selects a second, reviewed set of upstream sources and checks the changed
pin-label invocation. No upstream executable or deck is patched.
"""
import argparse
import ast
import hashlib
from pathlib import Path
import shutil
from xml.etree import ElementTree

import streaming_8x4_jane_street_release as release
import streaming_tt_signoff as signoff
from streaming_8x4_tt_rehearsal import TT_CHECKS, digest, file_record, file_spec, read_json, require

ROOT, TOP, PDK = release.ROOT, release.TOP, release.PDK
CURRENT = release.PrecheckRevision(
    action="cb8b42247b1281559588339aa31dc0229e10a273",
    support="18d837117bb87eb958fb0bd8702b498aed1652f7",
    pdk="e73adb4045731ddec21634146d536380057f6a26",
    action_files={
        "custom_gds/action.yml": "519603979d169c45111a20af4e410fa42e8d3e93ab2b19645e9b8045f663fcf4",
        "precheck/action.yml": "fbb5a88afe7e4f43c9c8cbb5d4fbf22df625f05c8c6f9d19842b8afc2494d00f",
    },
    precheck_sha="65bdc0b060298c136c90e072bf2cc9e318a6893acb58d88bd856a91c6c257de3",
    pin_label=True,
)
TECH_DATA = "14e9585db8d4187ca35f854ea5874f3aace975fa4ad06ff403dd967ee41c1e02"
KLAYOUT_TREE = "2f71ea9d6ecadbdf7c76e2c0607938186795395585b6e9407196f569d0016f98"
CHECKS = [*TT_CHECKS, "Verilog syntax check"]
# SHA-256 of newline-joined, sorted category names. KLayout emits no category
# for an empty zero-area result. The main deck must include every reviewed rule.
DECKS = {
    "pin_label": ("pin_label.drc", "396aebbb7b84c5cfa5c9ef997e2aa495e3fd09041827a6c4ea10caec343b74d6"),
    "sg13cmos5l": ("ihp-sg13cmos5l.drc", "88b3b0c5882cec737dd7355fc0c58624e182c5eedb2536f263473f5b69929c3a"),
    "zero_area": ("zeroarea.rb.drc", hashlib.sha256(b"").hexdigest()),
}
VIEWS = {
    f"{TOP}.gds": release.GDS,
    f"{TOP}.lef": "04a956a96fff1b7008d9c2f324866fbb8147e385f57244c81c3ab16474583efd",
    f"{TOP}.v": "6b50411924e8bcd369137c0187b25d08e2b0f1f1c5baafbce700a657d893d90e",
}
FROZEN = "frozen"
GUARD = "guard-03"
DESIGNS = (FROZEN, GUARD)
GUARD_VIEWS = {
    f"{TOP}.gds": "2a490f4a76476430fac18d8b6589bf18379849eb423703e6b593fad4226bda27",
    f"{TOP}.lef": "77289d9f2a07788a588d0a740e13555e5fb616cc22a4c04ca7f5c793a34a577a",
    f"{TOP}.v": "bb67b7e2eb2490981ac54c4d638b4f27794531e5851d7d77fd8857f599d246cc",
}
METADATA = {
    "info.yaml": "41ec64927b9f38f37b5f64bc2a8d979610d78bc917ea651c47b5aa1be6dd2207",
    "docs/info.md": "d5b40163e298e017b613d6b746dc1a8bda7d00ddbb32cca2c0157b8a701df5f8",
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
}


def add_design(parser):
    parser.add_argument("--design", choices=DESIGNS, default=FROZEN,
                        help="select one complete physical implementation (default frozen)")


def view_hashes(design):
    """Select by caller intent. A file or receipt never chooses its own checks."""
    require(design in DESIGNS, "Unknown submission design")
    return VIEWS if design == FROZEN else GUARD_VIEWS


def selected_checks(source, tech_data):
    """Resolve just the new list(tech_lef) declaration without executing Python."""
    assignments = [node for node in ast.parse(tech_data).body if isinstance(node, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "tech_lef" for t in node.targets)]
    require(len(assignments) == 1, "Expected one official tech_lef table")
    table = ast.literal_eval(assignments[0].value)
    require(type(table) is dict and table and all(type(k) is str for k in table), "Invalid tech_lef table")
    token = '"techs": list(tech_lef)'
    require(source.count(token) == 1, "Unexpected official technology selection")
    # Normalize a copy for the frozen inventory reader. Run the original file.
    return signoff.selected_checks(source.replace(token, '"techs": ' + repr(list(table))), PDK)


def inventory(directory):
    file_record(directory, "precheck.py", CURRENT.precheck_sha)
    file_record(directory, "tech_data.py", TECH_DATA)
    checks = selected_checks((directory / "precheck.py").read_text(), (directory / "tech_data.py").read_text())
    require(checks == CHECKS, "Review changes to the official CMOS5L inventory")
    return checks


def read_deck(path, deck, expected):
    root = ElementTree.parse(signoff.regular(path)).getroot()
    generator = root.findtext("generator", "")
    require(root.tag == "report-database" and root.findtext("top-cell") == TOP
            and generator.startswith("drc: script='") and generator.endswith("/" + deck + "'"),
            f"Wrong deck or top cell in {path}")
    require(len(root.findall("items")) == 1 and len(root.find("items")) == 0,
            f"Missing or nonempty marker list in {path}")
    categories = [c.findtext("name", "") for c in root.findall("categories/category")]
    require(len(root.findall("categories")) == 1 and all(categories)
            and hashlib.sha256("\n".join(sorted(categories)).encode()).hexdigest() == expected,
            f"Unexpected category inventory in {path}")
    return dict(categories=len(categories), markers=0, sha256=digest(path))


def read_reports(directory):
    result = signoff.precheck_result(directory / "results.xml", CHECKS, 0)
    result["decks"] = {
        name: read_deck(directory / f"drc_{name}.xml", deck, expected)
        for name, (deck, expected) in DECKS.items()
    }
    return result


def check_pdk(pdk):
    directory = pdk / PDK / "libs.tech/klayout"
    files = sorted(p for p in directory.rglob("*") if p.is_file())
    manifest = "".join(f"{digest(p)}  {p.relative_to(directory)}\n" for p in files)
    require(hashlib.sha256(manifest.encode()).hexdigest() == KLAYOUT_TREE, "KLayout PDK contents differ")


def staged_files(out, design=FROZEN):
    records = [file_record(out, k, v) for k, v in METADATA.items()]
    records += [file_record(out, "tt_submission/" + k, v) for k, v in view_hashes(design).items()]
    require(read_json(out / "tt_submission/pdk.json") == {"PDK": PDK}, "Wrong PDK")
    return records


def stage(out, views, design=FROZEN):
    """Take only the three physical inputs. Use tracked project metadata."""
    out.mkdir(parents=True, exist_ok=False)
    (out / "tt_submission").mkdir()
    (out / "docs").mkdir()
    for name, expected in view_hashes(design).items():
        file_record(views, name, expected)
        shutil.copyfile(views / name, out / "tt_submission" / name)
    for name, expected in METADATA.items():
        file_record(ROOT, name, expected)
        shutil.copyfile(ROOT / name, out / name)
    signoff.write(out / "tt_submission/pdk.json", {"PDK": PDK})
    return staged_files(out, design)


def run(out, deps, python, lease, timeout=4800, *, design=FROZEN):
    """Use a common lease across attempts, including independent checkouts."""
    pdk = deps / "pdk"
    check_pdk(pdk)
    release.run_precheck(out, deps / "support", deps / "action", pdk, python, lease.resolve(strict=True), timeout,
                         lambda: staged_files(out, design), view_hashes(design)[TOP + ".gds"],
                         revision=CURRENT, inventory=inventory)
    check_pdk(pdk)
    return verify(out, design)


def verify(out, design=FROZEN):
    """Reopen the actual outputs and require all checks, even on a green exit."""
    staged_files(out, design)
    return verify_run(out, view_hashes(design)[TOP + ".gds"])


def verify_run(out, gds_sha256):
    """Compare native reports to an independently bound input GDS."""
    require(digest(out / release.ASSETS["gds"]) == gds_sha256, "Precheck GDS changed")
    report = read_json(out / "precheck.json")
    directory = out / "precheck-run/tt/precheck"
    require(report["status"] == "pass" and report["exit_code"] == 0
            and report["cleanup"]["status"] == "absent" and report["checked_project_docs"] is True
            and report["github_artifact_created"] is False and report["target_gds_sha256"] == gds_sha256
            and report["action_revision"] == CURRENT.action and report["support_revision"] == CURRENT.support
            and report["pdk_revision"] == CURRENT.pdk and report["template_sha256"] == release.TEMPLATE_SHA
            and report["expected_checks"] == inventory(directory), "Precheck execution or revision mismatch")
    names = {file_spec(out, row)["path"] for row in report["artifacts"]}
    reports = directory / "reports"
    expected = {"results.xml", *(f"drc_{key}.xml" for key in DECKS)}
    require({"native-klayout.jsonl", "native-config.json", "precheck-run/precheck.log"} <= names
            and all((reports / f).relative_to(out).as_posix() in names for f in expected),
            "Missing precheck evidence")
    config = read_json(out / "native-config.json")
    require(config["schema"] == "pinwheel.entry-precheck-native.v1"
            and config["resource_policy"] == release.entry_policy(report["supervisor_seconds"], len(CHECKS))
            and report["klayout_image"] == config["image_id"], "Unexpected precheck runtime or resource plan")
    calls = release.checked_native(out, directory, Path(config["pdk"]), out / release.ASSETS["gds"],
                                   out / "native-klayout.jsonl", out / "native-config.json", pin_label=True)
    require(report["checks"] == calls and all(c["exit_code"] == 0 and c["report"] for c in calls),
            "Incomplete native KLayout calls")
    result = read_reports(reports)
    require(report["result"] == {k: v for k, v in result.items() if k != "decks"},
            "Precheck result differs from XML")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("views", "deps", "python", "lease", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    add_design(parser)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build"), "Use a fresh build directory")
    stage(out, args.views.resolve(strict=True), args.design)
    result = run(out, args.deps.resolve(strict=True), args.python.absolute(), args.lease.resolve(strict=True),
                 design=args.design)
    print(result)


if __name__ == "__main__":
    main()
