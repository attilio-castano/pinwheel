"""Compare a published Pinwheel release and a completed workflow with one local rehearsal."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from streaming_8x4_tt_rehearsal import decode_json, digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_package as package
import submission_precheck as tt

REPO = "attilio-castano/pinwheel"
URL = "https://github.com/" + REPO
WORKFLOW = "Pinwheel TTIHP27a release precheck"
FIELDS = "url,databaseId,headSha,headBranch,event,status,conclusion,workflowName,jobs,attempt"
ARTIFACTS = ("tt_submission", "precheck_reports", "pinwheel-verification")


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True, timeout=180,
                                   env=dict(os.environ, GH_HOST="github.com", GH_PROMPT_DISABLED="1",
                                            GH_NO_UPDATE_NOTIFIER="1"))


def run_info(run, commit):
    require(re.fullmatch("[1-9][0-9]*", run), "Use the numeric GitHub Actions run ID")
    data = decode_json(gh("run", "view", run, "--repo", REPO, "--json", FIELDS))
    require(data["databaseId"] == int(run) and data["url"] == URL + "/actions/runs/" + run
            and data["headSha"] == commit and data["event"] == "workflow_dispatch"
            and data["workflowName"] == WORKFLOW and data["attempt"] >= 1,
            "Expected Pinwheel's manual release run at the locally verified commit")
    jobs = data["jobs"]
    require(sorted(row["name"] for row in jobs) == ["gds", "precheck", "verify"]
            and all(row["status"] == "completed" and row["conclusion"] == "success"
                    for row in [data, *jobs]), "Release run and all three jobs must have succeeded")
    return data


def check_public(tag, commit):
    require(decode_json(gh("repo", "view", REPO, "--json", "url,visibility")) == dict(url=URL, visibility="PUBLIC"),
            "Pinwheel must be public")
    release = decode_json(gh("release", "view", tag, "--repo", REPO, "--json", "tagName,isDraft,url"))
    require(release == dict(tagName=tag, isDraft=False, url=f"{URL}/releases/tag/{tag}"),
            "Expected the published release")
    require(package.remote_tag(URL + ".git", "refs/tags/" + tag) == commit, "Release tag moved")


def compare(out, data, local, verify_demo):
    """Read the actual downloads. KLayout ran in the workflow, not on these downloads."""
    identity = package.hosted_identity(REPO, local["commit"], str(data["databaseId"]))
    checked = out / "pinwheel-verification"
    received = read_json(checked / "verified-submission.json")
    tag = received["release_tag"]
    design = local["design"]
    links = package.technical_links(identity, tag, design)
    # The job requires GITHUB_REF_TYPE=tag and records GITHUB_REF_NAME.
    # Also check the branch field if the API populated it for a tag.
    require(data["headBranch"] in (None, "", tag, "refs/tags/" + tag)
            and (checked / "pinwheel-links.md").read_text(encoding="utf-8") == links,
            "Release tag or technical links do not match this run")
    gates = local["gates"]
    hashes = package.artifact_hashes(out / "tt_submission", identity, design)
    geometry = gates["package"]["readback"]["geometry"]
    result = package.hosted_reports(out / "precheck_reports")
    require(received == dict(design=design, release_tag=tag, precheck=result,
                             artifact=dict(identity=identity, geometry=geometry, sha256=hashes)), "Downloaded views or reports differ from the hosted verification")
    log = checked / "portable-tests.log"
    require(decode_json(log.read_text().splitlines()[-1]) == gates["portable"], "Different public tests")
    directory = checked / "build/entry-demo/hosted"
    demo = verify_demo(directory)
    require(all(demo[k] == gates["demo"][k] for k in ("trace", "sensor")), "Hosted demo differs from local")
    return dict(tag=tag, design=design, identity=identity, attempt=data["attempt"],
                asset_sha256=gates["package"]["asset_sha256"],
                artifact=hashes, precheck=result, demo=demo["report_sha256"], portable=digest(log),
                verification=digest(checked / "verified-submission.json"), links=digest(checked / "pinwheel-links.md"))


def collect(run, local, verify_demo, snapshot):
    """Use only explicit IDs. Keep partial downloads and never update the local-pass report."""
    commit = local["commit"]
    data = run_info(run, commit)
    parent = tt.ROOT / "build/submission-downloads"
    require(parent.resolve() == parent, "Use a local download directory")
    parent.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=run + "-", dir=parent))
    print("GitHub downloads", out, flush=True)
    write(out / "run.json", data)
    for name in ARTIFACTS:
        gh("run", "download", run, "--repo", REPO, "--name", name, "--dir", str(out / name))
    require(not any(p.is_symlink() for p in out.rglob("*")), "Unexpected link in hosted artifacts")
    receipt = compare(out, data, local, verify_demo)
    tag = receipt["tag"]
    check_public(tag, commit)
    gh("release", "download", tag, "--repo", REPO, "--pattern", package.ASSET, "--dir", str(out))
    file_record(out, package.ASSET, receipt["asset_sha256"])
    require(data["attempt"] == run_info(run, commit)["attempt"] and snapshot() == commit,
            "Run attempt or local source changed during collection")
    write(out / "comparison.json", dict(receipt, local_tag=local["tag"], run_sha256=digest(out / "run.json")))
    print("Release ZIP, hosted checks, pin traces and links match the local rehearsal.")
    print("No eligibility decision, filing or fabrication approval.")
    print(out / "pinwheel-verification/pinwheel-links.md")
    return out
