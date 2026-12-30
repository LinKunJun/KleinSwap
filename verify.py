"""Check release contents and replay the Lean axiom queries. Python 3.9+."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'Proofs'

def check(ok, msg):
    if not ok:
        raise SystemExit(msg)

def parse(text):
    data = {}
    for name, values in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.M):
        data[name] = sorted(x.strip() for x in values.split(',') if x.strip())
    for name in re.findall(r"^'([^']+)' does not depend on any axioms", text, re.M):
        data[name] = []
    return data

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-only', action='store_true',
                        help='Check source fingerprints and recorded results without invoking Lean.')
    args = parser.parse_args()
    record = json.loads((ROOT / 'audit/results.json').read_text(encoding='utf-8'))
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in SRC.glob('*.lean')}
    keys = set(hashes) | set(record['modules'])
    changed = [k for k in sorted(keys) if hashes.get(k) != record['modules'].get(k)]
    check(not changed, 'Different or missing modules: ' + ', '.join(changed))
    for f in hashes:
        text = (SRC / f).read_text(encoding='utf-8')
        check(not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b', text), 'Review ' + f)
    ref = record['axioms']
    check(ref and parse((ROOT/'audit/axioms.txt').read_text(encoding='utf-8')) == ref,
          'Recorded axiom output does not match the manifest.')
    check(all('sorryAx' not in deps for deps in ref.values()), 'Unexpected axiom dependency.')
    print(f'{len(hashes)} Lean files match. {len(ref)} declaration reports match.')
    if args.source_only:
        return
    subprocess.run(['lake', 'build'], cwd=ROOT, check=True)
    run = subprocess.run(['lake', 'env', 'lean', '-R', 'Proofs', 'Proofs/MainResults.lean'],
                         cwd=ROOT, check=True, capture_output=True, text=True, encoding='utf-8')
    fresh = parse(run.stdout)
    check(fresh == ref, 'Lean reported different dependencies. Run the entry module to inspect them.')
    print('Build and axiom replay passed.')

if __name__ == '__main__':
    main()
