#!/usr/bin/env python3
"""Build and audit the witness library outside the default Lean build.

`PinwheelWitness` holds proofs that conditional theorems are not vacuous. They
replay long executions in the kernel (minutes, several GB), so `lake build`
skips them. This check builds them, requires every file under
`PinwheelWitness/` to be imported from `PinwheelWitness.lean`, and runs the
whole-library axiom audit with the witness modules loaded.

    python3 -B scripts/check-witness.py --tag NAME

Results go to `build/witness/NAME/report.json`; exit status 1 means a build,
coverage or audit failure.
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import lean_libraries

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = 'PinwheelWitness'
TARGETS = [(LIBRARY, [LIBRARY])]


def witness_modules(root=ROOT):
    """Witness modules reachable from the library root; reject unreachable files."""
    modules = lean_libraries.source_modules(root, TARGETS)
    seen = {name for name, _ in lean_libraries.ordered_modules(TARGETS, modules)}
    missing = sorted(modules.keys() - seen)
    if missing:
        raise RuntimeError(f'Witness files not imported from {LIBRARY}.lean: {missing}')
    return sorted(seen)


def audit_source(root=ROOT):
    """Include private witness declarations, whose names use the module path."""
    return lean_libraries.audit_source((root / 'test/ProofAudit.lean').read_text(), TARGETS)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--tag', required=True)
    args = parser.parse_args()
    if not args.tag.replace('-', '').replace('_', '').isalnum():
        parser.error('Use letters, numbers, hyphens or underscores in tags')
    out = ROOT / 'build/witness' / args.tag
    if out.exists():
        parser.error('Choose a fresh tag to preserve earlier witness evidence')
    lake = shutil.which('lake')
    if not lake:
        raise RuntimeError('Install the pinned Lean toolchain and put lake on PATH')
    modules = witness_modules()
    out.mkdir(parents=True)
    commands = []

    def run(command, label, *, reject=None):
        started = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        log = result.stdout + result.stderr
        (out / f'{label}.log').write_text(log)
        commands.append(dict(label=label, command=[str(c) for c in command], exit_code=result.returncode,
                             seconds=round(time.monotonic() - started, 1)))
        print(f'{label}: exit {result.returncode} in {commands[-1]["seconds"]} s', flush=True)
        if reject is not None:
            if result.returncode != 1 or reject not in log or 'forbiddenUnused' not in log:
                raise RuntimeError(f'{label} did not reject the unused private axiom:\n{log[-4000:]}')
        elif result.returncode:
            raise RuntimeError(f'{label} failed:\n{log[-4000:]}')
        return log

    run([lake, 'build', LIBRARY], 'build')
    audit = out / 'WitnessAudit.lean'
    audit.write_text(audit_source())
    log = run([lake, 'env', 'lean', audit], 'axioms')
    counts = re.search(r'Pinwheel audit: (\d+) declarations, (\d+) theorems;', log)
    if not counts:
        raise RuntimeError('Missing witness audit summary')
    # No real proof uses this declaration. The private-name filter alone
    # must find it. Give the scratch file the same module prefix as a witness.
    control = out / LIBRARY / 'PrivateControl.lean'
    control.parent.mkdir()
    control.write_text(audit.read_text().removesuffix('#audit_pinwheel\n') +
                       'private axiom forbiddenUnused : False\n#audit_pinwheel\n')
    run([lake, 'env', 'lean', '-R', out, control], 'reject-unused-private-axiom',
        reject=f'Unapproved axioms in _private.{LIBRARY}.PrivateControl.')
    report = dict(modules=modules, audited_declarations=int(counts[1]), audited_theorems=int(counts[2]),
                  unused_private_axiom_rejected=True, commands=commands)
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'Witness check passed: {out / "report.json"}', flush=True)


if __name__ == '__main__':
    try:
        main()
    except RuntimeError as error:
        print(f'FAILED: {error}', file=sys.stderr)
        sys.exit(1)
