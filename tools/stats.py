"""Count the nodes of the skeleton, file by file.

Usage: stats.py LEANDIR. A node is a `theorem`; it is open when its proof
contains `sorry`. Also counts definitions and structures, nodes whose doc
comment says PROVISIONAL or UNSURE, and lines, and checks that every file
starts with `module`. Exits non-zero if a file lacks the header or an open
node has no doc comment.
"""
# Standard Library
from pathlib import Path
import re
import sys

ORDER = ['Defs', 'Grid', 'Iso', 'Box', 'Tiling', 'Crossing', 'Corners', 'Spine', 'H1',
         'H1Top', 'ThreeCopy', 'CaseII2Long', 'CaseII2', 'CaseII3Square', 'CaseII3',
         'CaseII', 'SearchBridge', 'CaseI', 'CaseIOpposite', 'Main']
# Third increment, case (I): files are counted when they exist.
ORDER3 = ['PolyDivisibility', 'Frame5', 'Frame5Sides', 'Frame5Tools', 'Frame5Lemmas', 'AllEqual',
          'FourCorners', 'ThreeCorners', 'ThreeN', 'ThreeOTall', 'ThreeOWide',
          'AdjacentN', 'AdjacentO', 'OppositeN', 'OppositeO', 'CaseIClosure']
DECL = re.compile(r'^(?:@\[simp\] )?(?:noncomputable )?(theorem|def|structure|abbrev)\s+(\S+)')


def declarations(text):
    """Yield (kind, name, doc, body) for each top-level declaration."""
    lines = text.split('\n')
    starts = [i for i, l in enumerate(lines) if DECL.match(l)]
    for n, i in enumerate(starts):
        kind, name = DECL.match(lines[i]).groups()
        j = i - 1
        while j >= 0 and lines[j].strip() in ('open Classical in',):
            j -= 1
        doc = ''
        if j >= 0 and lines[j].rstrip().endswith('-/'):
            k = j
            while k >= 0 and not lines[k].startswith('/--'):
                k -= 1
            doc = '\n'.join(lines[k:j + 1]) if k >= 0 else ''
        end = starts[n + 1] if n + 1 < len(starts) else len(lines)
        body = '\n'.join(lines[i:end])
        body = body.split('\n/--')[0]
        yield kind, name, doc, body


def main(leandir):
    lib = Path(leandir) / 'PolyominoOddOrder'
    bad = 0
    tot = [0] * 6
    print(f'{"file":<15}{"lines":>6}{"nodes":>6}{"proved":>7}{"open":>5}{"defs":>5}{"provisional":>12}{"unsure":>7}')
    names = ORDER + [n for n in ORDER3 if (lib / f'{n}.lean').exists()]
    for name in names:
        text = (lib / f'{name}.lean').read_text(encoding='utf-8')
        if not text.startswith('module\n'):
            print(f'{name}: no module header')
            bad += 1
        nodes = opened = defs = prov = unsure = 0
        for kind, dname, doc, body in declarations(text):
            if kind != 'theorem':
                defs += 1
                continue
            nodes += 1
            is_open = bool(re.search(r'^\s*sorry\s*$', body, flags=re.M))
            opened += is_open
            prov += 'PROVISIONAL' in doc
            unsure += 'UNSURE' in doc
            if is_open and not doc:
                print(f'{name}: open node without doc comment: {dname}')
                bad += 1
        lines = text.count('\n')
        row = [lines, nodes, nodes - opened, opened, defs, prov]
        print(f'{name:<15}{lines:>6}{nodes:>6}{nodes - opened:>7}{opened:>5}{defs:>5}{prov:>12}{unsure:>7}')
        tot = [x + y for x, y in zip(tot, row)]
    print(f'{"total":<15}{tot[0]:>6}{tot[1]:>6}{tot[2]:>7}{tot[3]:>5}{tot[4]:>5}{tot[5]:>12}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
