"""Prepare the local custom-GDS inputs and independently read back a TT artifact."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from streaming_8x4_jane_street_release import BUNDLE_ARCHIVE_SHA, RTL, convert_staged_gds, layouts_equal
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from submission_precheck import (
    CURRENT, FROZEN, GUARD, METADATA, PDK, ROOT, TOP, VIEWS, add_design, read_reports, staged_files, view_hashes,
)
import streaming_tt_signoff as signoff

ASSET = "pinwheel-ttihp27a.zip"
INPUTS = {
    **METADATA,
    "NOTICE": "72f40773892996ecc7bfecc7d4cc10294b2ac6e3467d003469722fa9585297e8",
    **{"src/" + name: sha for name, sha in RTL.items()},
    **{"release/" + name: sha for name, sha in VIEWS.items()},
}
OAS = f"tt_submission/{TOP}.oas"
COMMIT = "tt_submission/commit_id.json"
ARTIFACT = {*METADATA, *("tt_submission/" + name for name in VIEWS),
            OAS, COMMIT, "tt_submission/pdk.json"}
PREVIEW = dict(app="Pinwheel local preview", commit=None, repo=None, workflow_url=None)
ACTION_TAG = "refs/tags/ttihp27a"


def remote_tag(url, refname):
    """Resolve an annotated or lightweight tag without changing refs."""
    peeled = refname + "^{}"
    lines = subprocess.check_output(["git", "ls-remote", "--exit-code", url, refname, peeled],
                                    text=True, timeout=60, env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
    refs = {}
    for row in lines.splitlines():
        sha, ref = row.split("\t")
        require(ref in (refname, peeled) and ref not in refs and re.fullmatch("[0-9a-f]{40}", sha),
                "Unexpected release ref")
        refs[ref] = sha
    require(refname in refs, f"Missing {refname} tag")
    return refs.get(peeled, refs[refname])


def check_action_tag():
    """Check the upstream release without trusting an unreviewed action."""
    target = remote_tag("https://github.com/TinyTapeout/tt-gds-action.git", ACTION_TAG)
    require(target == CURRENT.action, f"Tiny Tapeout now points to {target}. Review changes and rehearse before release.")
    return dict(tag=ACTION_TAG, commit=target)


def manifest(design):
    if design == FROZEN:
        return INPUTS
    views = view_hashes(design)
    require(views.keys() == VIEWS.keys(), "Incomplete submission design")
    return {**INPUTS, **{"release/" + name: sha for name, sha in views.items()}}


def inputs(directory, design=FROZEN):
    return [file_record(directory, name, sha) for name, sha in sorted(manifest(design).items())]


def source_inputs():
    """The public tag must itself contain the reviewed RTL, metadata and notices."""
    return [file_record(ROOT, k, v) for k, v in INPUTS.items() if not k.startswith("release/")]


def copy_inputs(out, views, rtl, design=FROZEN):
    """Use regenerated RTL and only the physical views from the selected handoff."""
    out.mkdir(parents=True, exist_ok=False)
    for name, expected in manifest(design).items():
        if name.startswith("release/"):
            root, relative = views, Path(name).name
        elif name.startswith("src/"):
            root, relative = rtl, Path(name).name
        else:
            root, relative = ROOT, name
        file_record(root, relative, expected)
        (out / name).parent.mkdir(exist_ok=True)
        shutil.copyfile(root / relative, out / name)
    return inputs(out, design)


def write_zip(archive, directory, paths):
    """Deterministic entries, independent of checkout times and absolute paths."""
    with ZipFile(archive, "x") as z:
        for name in sorted(paths):
            info = ZipInfo(name)
            info.external_attr = 0o100644 << 16
            z.writestr(info, (directory / name).read_bytes(), compress_type=ZIP_DEFLATED)


def verify_zip(archive, expected):
    """Read every member without extracting or trusting timestamps or directory order."""
    with ZipFile(archive) as z:
        require(sorted(z.namelist()) == sorted(expected), "Unexpected package members")
        for name, sha in expected.items():
            require(z.getinfo(name).file_size <= 40 * 1024 * 1024, "Unexpected submission file size")
            with z.open(name) as stream:
                require(hashlib.file_digest(stream, "sha256").hexdigest() == sha, "Changed ZIP member: " + name)


def unpack(archive, directory, paths):
    """Copy only the named files into new paths. Never honor archive paths or modes."""
    with ZipFile(archive) as z:
        require(sorted(z.namelist()) == sorted(paths), "Missing, duplicate or unexpected archive members")
        for name in sorted(paths):
            info = z.getinfo(name)
            require(info.file_size <= 40 * 1024 * 1024, "Unexpected submission file size")
            target = directory / name
            target.parent.mkdir(parents=True, exist_ok=True)
            require(not target.parent.is_symlink() and target.resolve().is_relative_to(directory.resolve()),
                    "Archive destination leaves the workspace")
            with z.open(info) as src, target.open("xb") as dst:
                shutil.copyfileobj(src, dst)


def prepare(archive, directory, design=FROZEN):
    members = manifest(design)
    verify_zip(archive, members)
    unpack(archive, directory, members)
    return inputs(directory, design)


def restore_views(directory, *, bundle=None, asset=None, design=FROZEN):
    """Recover just the three immutable views without installing any archived code."""
    require((bundle is None) != (asset is None), "Select one physical source")
    views = view_hashes(design)
    files = {}
    if bundle is not None:
        require(design == FROZEN, "The rehearsal archive is only for the frozen fallback")
        require(digest(bundle) == BUNDLE_ARCHIVE_SHA, "Unexpected rehearsal archive")
        paths = {f"bundle/package/{kind}/{TOP}.{suffix}": f"{TOP}.{suffix}"
                 for kind, suffix in (("gds", "gds"), ("lef", "lef"), ("verilog", "v"))}
        with tarfile.open(bundle, "r|gz") as src:
            for item in src:
                if item.name in paths:
                    name = paths[item.name]
                    require(item.isfile() and name not in files and item.size <= 40 * 1024 * 1024,
                            "Unexpected rehearsal member")
                    files[name] = src.extractfile(item).read()
    else:
        with ZipFile(asset) as src:
            require(sorted(src.namelist()) == sorted(manifest(design)), "Unexpected asset inventory")
            for path, expected in manifest(design).items():
                require(src.getinfo(path).file_size <= 40 * 1024 * 1024, "Unexpected release member")
                data = src.read(path)
                require(hashlib.sha256(data).hexdigest() == expected, "Release input changed: " + path)
                if path.startswith("release/"):
                    files[Path(path).name] = data
    require({k: hashlib.sha256(v).hexdigest() for k, v in files.items()} == views, "Wrong physical views")
    directory.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        with (directory / name).open("xb") as dest:
            dest.write(data)
    return [file_record(directory, k, v) for k, v in sorted(views.items())]


def hosted_identity(repository, commit, run):
    require(re.fullmatch(r"[\w.-]+/[\w.-]+", repository) and re.fullmatch(r"[a-f0-9]{40}", commit)
            and re.fullmatch(r"[1-9][0-9]*", run), "Expected GitHub repository, commit SHA and run ID")
    url = "https://github.com/" + repository
    return dict(app="custom_gds action", repo=url, commit=commit, workflow_url=f"{url}/actions/runs/{run}")


def technical_links(identity, tag, design=FROZEN):
    """Public links for the organizer form, generated only after artifact readback."""
    require(re.fullmatch("[a-zA-Z0-9][a-zA-Z0-9._-]*", tag) and identity["commit"] and identity["repo"]
            and identity["workflow_url"], "Expected a hosted release, never a local preview")
    gds = view_hashes(design)[TOP + ".gds"]
    repo, commit = identity["repo"], identity["commit"]
    blob, tree = (f"{repo}/{kind}/{commit}" for kind in ("blob", "tree"))
    extra = ""
    if design == GUARD:
        extra = f"""- [Edit a sensor program on the same instance]({blob}/docs/jane-street-8x4-entry.md#change-a-running-program)
- [Physical build, tool versions and checks]({blob}/docs/research/streaming-8x4-guard-release-20261228.md#physical-build)
- [License]({blob}/LICENSE) and [notices]({blob}/NOTICE)
"""
    return f"""# Pinwheel 8×4 entry links

These links identify the source and results for this run. Review eligibility
and supply team information privately before filing.

- [Public repository at the reviewed revision]({tree})
- [Architecture, verification and AI use]({blob}/docs/jane-street-8x4-entry.md)
- [Instruction set]({blob}/docs/protocols/streaming-ready.md#instruction-representation)
- [Assembler and compiler]({blob}/scripts/streaming_ready_compile.py)
- [Host interface]({blob}/docs/protocols/streaming-continuation.md#quad-host-wire-format)
- [Pinout and first transaction]({blob}/docs/info.md)
- [New protocol example]({blob}/scripts/streaming_ready_hx711.py)
- [Generated RTL]({tree}/src) and [tests]({tree}/test)
- [Reproduce the demo]({blob}/docs/submission.md#run-the-demo)
{extra}- [Release input ZIP]({repo}/releases/download/{tag}/{ASSET})
- [GDS, precheck and gate replay]({identity['workflow_url']})

The ZIP contains the reviewed `{design}` inputs with GDS SHA-256
`{gds}`. The run contains Tiny Tapeout’s
generated artifact, check reports and Pinwheel's comparison to the RTL.
"""


def artifact_hashes(directory, identity, design=FROZEN):
    names = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if not p.is_dir()}
    require(names == ARTIFACT, "Unexpected Tiny Tapeout artifact contents")
    require(all(not p.is_symlink() for p in directory.rglob("*")), "Unexpected artifact symlink")
    staged_files(directory, design)
    require(read_json(directory / COMMIT) == identity, "Wrong submission provenance")
    return {k: digest(directory / k) for k in sorted(names)}


def artifact(directory, identity, design=FROZEN):
    hashes = artifact_hashes(directory, identity, design)
    # OASIS representation can differ between builds. Compare layout and labels.
    geometry = layouts_equal(directory / f"tt_submission/{TOP}.gds", directory / OAS)
    return dict(identity=identity, geometry=geometry, sha256=hashes)


def hosted_reports(directory):
    return dict(read_reports(directory), results_xml_sha256=digest(directory / "results.xml"))


def package(out, candidate, precheck, deb, design=FROZEN):
    """Assemble two different ZIPs and reopen both, including the GDS/OASIS pair."""
    inputs(candidate, design)
    staged_files(precheck, design)
    convert_staged_gds(precheck, deb, gds_sha256=view_hashes(design)[TOP + ".gds"])
    signoff.write(precheck / COMMIT, PREVIEW)
    out.mkdir(parents=True, exist_ok=False)
    asset = out / ASSET
    preview = out / "tt_submission-local-preview.zip"
    write_zip(asset, candidate, manifest(design))
    write_zip(preview, precheck, ARTIFACT)
    prepare(asset, out / "checked-inputs", design)
    unpack(preview, out / "checked-preview", ARTIFACT)
    verified = artifact(out / "checked-preview", PREVIEW, design)
    for name, sha in verified["sha256"].items():
        require(sha == digest(precheck / name), "Local preview differs from staging")
    return dict(design=design, asset_sha256=digest(asset), preview_sha256=digest(preview), readback=verified,
                hosted=False, submitted=False)


def verify_package(directory, precheck, receipt, design=FROZEN):
    staged_files(precheck, design)
    require(receipt["design"] == design and receipt == read_json(directory / "receipt.json")
            and receipt["hosted"] is False and receipt["submitted"] is False, "Local package receipt changed")
    preview = "tt_submission-local-preview.zip"
    file_record(directory, ASSET, receipt["asset_sha256"])
    file_record(directory, preview, receipt["preview_sha256"])
    verify_zip(directory / ASSET, manifest(design))
    checked = receipt["readback"]
    conversion = read_json(precheck / "conversion.json")
    require(conversion["target_gds_sha256"] == view_hashes(design)[TOP + ".gds"]
            and checked["identity"] == read_json(precheck / COMMIT) == PREVIEW
            and checked["geometry"] == conversion["geometry"]
            and checked["geometry"]["geometry_tolerance_dbu"] == 0
            and checked["sha256"] == {k: digest(precheck / k) for k in ARTIFACT},
            "Preview provenance or checked geometry differs")
    verify_zip(directory / preview, checked["sha256"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check-action", help="compare the public ttihp27a tag with the rehearsed commit")
    stage = commands.add_parser("prepare")
    stage.add_argument("archive", type=Path)
    stage.add_argument("directory", type=Path)
    restore = commands.add_parser("restore-views")
    restore.add_argument("directory", type=Path)
    source = restore.add_mutually_exclusive_group(required=True)
    source.add_argument("--bundle", type=Path)
    source.add_argument("--asset", type=Path)
    pack = commands.add_parser("pack")
    for name in ("out", "candidate", "precheck", "deb"):
        pack.add_argument(name, type=Path)
    check = commands.add_parser("verify-hosted")
    check.add_argument("directory", type=Path)
    check.add_argument("reports", type=Path)
    check.add_argument("--tag", help="also write public technical links for this release tag")
    for name in ("repository", "commit", "run"):
        check.add_argument("--" + name, required=True)
    for command in (stage, restore, pack, check):
        add_design(command)
    args = parser.parse_args()
    source_inputs()
    if args.command == "check-action":
        result = check_action_tag()
    elif args.command == "prepare":
        result = prepare(args.archive, args.directory, args.design)
    elif args.command == "restore-views":
        result = restore_views(args.directory, bundle=args.bundle, asset=args.asset, design=args.design)
    elif args.command == "pack":
        from submission_precheck import verify
        precheck = args.precheck.resolve(strict=True)
        verify(precheck, args.design)
        result = package(args.out.resolve(), args.candidate.resolve(strict=True), precheck, args.deb, args.design)
        verify(precheck, args.design)
        signoff.write(args.out / "receipt.json", result)
    else:
        identity = hosted_identity(args.repository, args.commit, args.run)
        result = dict(design=args.design, artifact=artifact(args.directory, identity, args.design),
                      precheck=hosted_reports(args.reports))
        if args.tag:
            links = technical_links(identity, args.tag, args.design)
            result["release_tag"] = args.tag
            with Path("pinwheel-links.md").open("x", encoding="utf-8") as f:
                f.write(links)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
