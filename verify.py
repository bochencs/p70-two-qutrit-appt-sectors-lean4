"""Validate the fixed release files and replay the local Lean modules."""

import hashlib
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
MODULES = ('Bisect', 'Blocks', 'Budgets', 'Closure', 'Core', 'Cross', 'Endpoint', 'Exchange',
           'Factors', 'FilterCost', 'Filtered', 'Hull', 'Normal', 'Parity', 'Payment',
           'ProductPoint', 'RawParity', 'Residual', 'Rounding', 'Schmidt', 'Sectors', 'Sharp',
           'Singular', 'Spectral', 'Twirl', 'Two', 'Weighted', 'WingFilter', 'Zero')
SOURCES = tuple(f'P70/{module}.lean' for module in MODULES)
FILES = {
    *SOURCES, 'P70.lean', 'README.md', 'lake-manifest.json', 'lakefile.toml',
    'lean-toolchain', 'lean_verification_output.txt', 'main.pdf', 'main.tex', 'verify.py',
}


def check_files():
    source_dir = ROOT / 'P70'
    if source_dir.is_symlink() or set(source_dir.glob('*.lean')) != {ROOT / name for name in SOURCES}:
        raise SystemExit('Unexpected Lean module set')
    remaining = FILES.copy()
    manifest = ROOT / 'SHA256SUMS'
    if manifest.is_symlink():
        raise SystemExit('Invalid manifest')
    for line in manifest.read_text().splitlines():
        digest, name = line.split('  ', 1)
        if name not in remaining:
            raise SystemExit(f'Unexpected or duplicate entry: {name}')
        remaining.remove(name)
        path = ROOT / name
        if path.resolve() != path or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f'Invalid file: {name}')
    if remaining:
        raise SystemExit(f'Missing entries: {sorted(remaining)}')


def run(*args):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    if 'warning:' in result.stdout.lower():
        raise SystemExit('Unexpected warning')
    return result.stdout


def expected_audit():
    names = []
    for path in (*SOURCES, 'P70.lean'):
        source = (ROOT / path).read_text()
        if re.search(r'\b(sorry|admit|native_decide|axiom)\b|(?<!#print )\baxioms\b|\bimport Mathlib\s*$',
                     source, re.MULTILINE):
            raise SystemExit(f'Forbidden declaration or import: {path}')
        names.extend(re.findall(r"^theorem ([\w.']+)", source, re.MULTILINE))
    if len(names) != 175 or len(set(names)) != len(names):
        raise SystemExit('Invalid theorem list')
    axioms = '[propext, Classical.choice, Quot.sound]'
    return [f"'P70.{name}' depends on axioms: {axioms}" for name in names]


def check_replay(lines):
    expected = ['replaying P70', *(f'replaying P70.{name}' for name in MODULES)]
    if sorted(line for line in lines if line.startswith('replaying P70')) != sorted(expected):
        raise SystemExit('Unexpected replay list')


def check_record(expected):
    record = (ROOT / 'lean_verification_output.txt').read_text()
    if re.search(r'warning:|error:', record, re.IGNORECASE):
        raise SystemExit('Unexpected diagnostic in recorded output')
    lines = record.splitlines()
    if [line for line in lines if line.startswith("'P70.")] != expected:
        raise SystemExit('Recorded axiom audit failed')
    check_replay(lines)


if __name__ == '__main__':
    check_files()
    expected = expected_audit()
    check_record(expected)
    run('lake', 'build')
    if run('lake', 'env', 'lean', 'P70.lean').splitlines() != expected:
        raise SystemExit('Axiom audit failed')
    check_replay(run('lake', 'env', 'leanchecker', '--verbose', 'P70').splitlines())
