"""Verify that every theorem listed in comparator.json is declared in Challenge.lean
and builds cleanly alongside Solution.lean.

Usage: python3 tools/comparator_check.py LEANDIR
"""
# Standard Library
import json
from pathlib import Path
import re
import subprocess
import sys


def main(leandir):
    leandir = Path(leandir)
    comp = json.loads((leandir / 'comparator.json').read_text(encoding='utf-8'))
    challenge = (leandir / 'Challenge.lean').read_text(encoding='utf-8')
    declared = {
        'PolyominoOddOrder.' + n
        for n in re.findall(r'^theorem (\w+)', challenge, flags=re.M)
    }
    expected = comp.get('theorem_names', [])
    missing = [n for n in expected if n not in declared]
    print('theorems compared:', len(expected))
    print('missing from Challenge.lean:', len(missing))
    if missing:
        print('missing:', missing)
        return 1
    proc = subprocess.run(
        ['lake', 'build', 'Challenge', 'Solution'],
        cwd=str(leandir),
        check=False,
    )
    return proc.returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
